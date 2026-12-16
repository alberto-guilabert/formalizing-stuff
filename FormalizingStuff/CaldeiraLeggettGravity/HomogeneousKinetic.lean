module

public import FormalizingStuff.CaldeiraLeggettGravity.TensorCoordinates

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

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
