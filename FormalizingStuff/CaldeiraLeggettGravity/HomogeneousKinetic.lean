module

public import FormalizingStuff.CaldeiraLeggettGravity.TensorCoordinates
import Mathlib.Tactic.Linarith

/-! # The two homogeneous kinetic tests of P9

For the metric alone there is one trace and one trace-free momentum
space. No character integrals or additional momentum frames are needed
for this step. The spin-2 test suffices for longitudinal regularity.
The trace test is also used for the full determinant.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
open Variation

variable {C E V U : Type} [Fintype C] [DecidableEq C]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Coordinates C) (D : ADM E V) (b : E) (A : (C → ℝ) →ₗ[ℝ] E)
    [Fintype U] [DecidableEq U]

/-- P9 in specified homogeneous momentum coordinates, without a sign condition. -/
def kineticTest (B : (U → ℝ) →ₗ[ℝ] Tensor) : Prop :=
  let R := A.comp (e.read.comp B)
  IsUnit (Frame.block (hessian D.energy b) R R).det

variable {e D b A}

theorem kineticTest.detect {B : (U → ℝ) →ₗ[ℝ] Tensor} (test : kineticTest e D b A B)
    (sym : ∀ v, (B v)ᵀ = B v) (u : U → ℝ)
    (vanish : ∀ v, (B v * e.operator (kinetic D b A) (B u)).trace = 0) : u = 0 := by
  let R := A.comp (e.read.comp B)
  let K := Frame.block (hessian D.energy b) R R
  have he : K *ᵥ u = 0 := by
    funext i
    have h := vanish (Pi.single i 1)
    rw [e.pairing _ _ _ (sym _), kinetic, Frame.pairing] at h
    rw [← single_one_dotProduct i (K *ᵥ u), Frame.pairing]
    exact h
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det K).mpr test)
  exact inj (he.trans (mulVec_zero K).symm)

/-- No assumption about the scalar momentum is used here. -/
theorem spinTwo_injective (p9 : kineticTest e D b A spinTwo)
    (X : Tensor) (sx : Xᵀ = X) (tr : X.trace = 0)
    (hz : e.operator (kinetic D b A) X = 0) : X = 0 := by
  obtain ⟨v,rfl⟩ := (spinTwo_range X).mpr ⟨sx,tr⟩
  have h : v = 0 := p9.detect (fun w => ((spinTwo_range _).mp ⟨w,rfl⟩).1) v
    (by intro w; rw [hz, Matrix.mul_zero, trace_zero])
  rw [h, map_zero]

/-- Covariance removes the mixed block. Pair the remaining trace
component with the spin-0 tests, then use the spin-2 test on the rest. -/
theorem RotationData.full (rot : RotationData e D b A)
    (p0 : kineticTest e D b A spinZero) (p2 : kineticTest e D b A spinTwo) :
    IsUnit (kinetic D b A).det := by
  let K := kinetic D b A
  let L := e.operator K
  obtain ⟨c,_,hc⟩ := scalar_action L rot.covariance (spinTwo_injective p2)
  suffices ∀ u, K *ᵥ u = 0 → u = 0 by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v he
    exact sub_eq_zero.mp (this (u - v) (by rw [mulVec_sub, he, sub_self]))
  intro u hu
  let X := e.write u
  have hz : L X = 0 := by
    change e.write (K *ᵥ e.read (e.write u)) = 0
    rw [e.right, hu, map_zero]
  let t : Fin 1 → ℝ := fun _ => X.trace / 3
  let Y := X - spinZero t
  have sym (v) : (spinZero v)ᵀ = spinZero v := by simp [spinZero]
  have sy : Yᵀ = Y := by unfold Y X; rw [transpose_sub, sym, e.sym]
  have tr : Y.trace = 0 := by simp [Y, trace_sub, spinZero, trace_smul, t]
  have hy := hc Y sy tr
  have he : L (spinZero t) = -(c • Y) := by
    rw [← hy, show Y = X - spinZero t from rfl, map_sub, hz, zero_sub, neg_neg]
  have ht : t = 0 := by
    apply p0.detect sym
    intro v
    change (spinZero v * L (spinZero t)).trace = 0
    rw [he]
    simp [spinZero, trace_smul, tr]
  have eq : X = 0 := by
    apply spinTwo_injective p2 X (e.sym _) _ hz
    simpa [Y, ht] using tr
  unfold X at eq
  rw [← e.right u, eq, map_zero]

variable {E₀ M N B : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [Fintype N] [DecidableEq N] [DecidableEq M] [DecidableEq B]

omit [DecidableEq C] [Fintype C] in
/-- The homogeneous Hessian may be computed on a smaller space of
constant fields and with a volume factor in front of the Hamiltonian. -/
theorem homogeneous_pullback (D : ADM E V) (j : E₀ →L[ℝ] E) (vol : ℝ)
    (x u v : E₀) : hessian (fun y => vol * D.energy (j y)) x u v =
      vol * hessian D.energy (j x) (j u) (j v) := by
  let H := fun y => vol * D.energy (j y)
  have h : ContDiffAt ℝ 2 H x := (contDiff_const.mul (D.smooth.comp j.contDiff)).contDiffAt
  have diag (w) : hessian H x w w = vol * hessian D.energy (j x) (j w) (j w) := by
    rw [← line h, ← line D.smooth.contDiffAt]
    let f := fun t : ℝ => D.energy (j x + t • j w)
    have he : (fun t : ℝ => H (x + t • w)) = fun t => vol * f t := by
      ext t
      simp [H, f]
    rw [he, show deriv (fun t => vol * f t) = fun t => vol * deriv f t from
      funext fun _ => deriv_const_mul_field vol, deriv_const_mul_field]
  have add := diag (u + v)
  simp only [map_add, add_apply] at add
  rw [Variation.symmetric h v u, Variation.symmetric D.smooth.contDiffAt (j v) (j u),
    diag u, diag v] at add
  change hessian H x u v = _
  linarith only [add]

omit [DecidableEq C] in
/-- Transport the retained P9 test of a homogeneous frame into the common
jet coordinates. Only the momentum columns have to match. The map j
inserts constant fields into the jets, so it need not be onto. -/
theorem kineticTest.of_frame {D : ADM E V} {A : (C → ℝ) →ₗ[ℝ] E}
    {basis : (U → ℝ) →ₗ[ℝ] Tensor}
    (F : Frame E₀ M N B) (j : E₀ →L[ℝ] E) (vol : ℝ) (x : E₀)
    (changeBasis : (U → ℝ) ≃ₗ[ℝ] (N → ℝ))
    (columns : ∀ u, j (F.momentum (changeBasis u)) = A (e.read (basis u)))
    (p9 : IsUnit (F.even (hessian (fun y => vol * D.energy (j y)) x)).K.det) :
    kineticTest e D (j x) A basis := by
  let R := A.comp (e.read.comp basis)
  let K := Frame.block (hessian D.energy (j x)) R R
  let K₀ := (F.even (hessian (fun y => vol * D.energy (j y)) x)).K
  have pair (v u) : changeBasis v ⬝ᵥ K₀ *ᵥ changeBasis u = vol * (v ⬝ᵥ K *ᵥ u) := by
    unfold K₀ K
    rw [Frame.even, Frame.pairing, Frame.pairing, homogeneous_pullback, columns, columns]
    rfl
  suffices ∀ u, K *ᵥ u = 0 → u = 0 by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v he
    exact sub_eq_zero.mp (this (u - v) (by rw [mulVec_sub, he, sub_self]))
  intro u hu
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det K₀).mpr p9)
  apply changeBasis.injective
  apply hi
  rw [map_zero, mulVec_zero]
  funext i
  have eq := pair (changeBasis.symm (Pi.single i 1)) u
  rw [changeBasis.apply_symm_apply, single_one_dotProduct, hu, dotProduct_zero, mul_zero] at eq
  exact eq

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
