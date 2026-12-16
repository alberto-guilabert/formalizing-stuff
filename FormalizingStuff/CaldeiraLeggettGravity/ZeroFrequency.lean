module

public import FormalizingStuff.CaldeiraLeggettGravity.KineticCovariance

/-! # The zero mode of the full polynomial momentum symbol

Pair every undifferentiated insertion and Hessian with the real
two-dimensional identity. The remaining terms have at least one
spatial derivative. Factor one wavevector coordinate from each such
monomial, absorbing the real complex-structure matrix into its coefficient.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
open Variation JetSymbol SpatialMomentum

variable {J C I U : Type}

def copies (M : Matrix J C ℝ) := Matrix.kronecker M (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem copies_transpose (M : Matrix J C ℝ) : (copies M)ᵀ = copies Mᵀ := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp [copies, kroneckerMap_apply, Matrix.one_apply, eq_comm]

theorem copies_mul [Fintype C] (M : Matrix J C ℝ) (N : Matrix C I ℝ) :
    copies M * copies N = copies (M * N) := by
  exact (Matrix.mul_kronecker_mul M N (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).symm.trans
    (by rw [Matrix.one_mul]; rfl)

theorem copies_apply [Fintype C] (M : Matrix J C ℝ) (v : C × Fin 2 → ℝ) (i : J) (r : Fin 2) :
    (copies M *ᵥ v) (i,r) = (M *ᵥ fun j => v (j,r)) i := by
  simp [copies, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]

theorem copies_unit [Fintype C] [DecidableEq C] {K : Matrix C C ℝ} (hk : IsUnit K.det) :
    IsUnit (copies K).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have hn := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det K).mpr hk)
  funext ⟨i,r⟩
  have he' : K *ᵥ (fun j => x (j,r)) = K *ᵥ (fun j => y (j,r)) := by
    funext j
    rw [← copies_apply, ← copies_apply, he]
  exact congrFun (hn he') i

def coordinates [DecidableEq C] (A : (C → ℝ) →ₗ[ℝ] (J → ℝ)) : Matrix J C ℝ :=
  Matrix.of fun i j => A (Pi.single j 1) i

theorem pullback [Fintype J] [DecidableEq J] [DecidableEq C]
    (G : (J → ℝ) →L[ℝ] (J → ℝ) →L[ℝ] ℝ) (A : (C → ℝ) →ₗ[ℝ] (J → ℝ)) :
    (coordinates A)ᵀ * Frame.block G LinearMap.id LinearMap.id * coordinates A = Frame.block G A A := by
  ext i j
  have h := Frame.pairing G (LinearMap.id : (J → ℝ) →ₗ[ℝ] (J → ℝ)) LinearMap.id
    (A (Pi.single i 1)) (A (Pi.single j 1))
  rw [Matrix.mul_assoc]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, coordinates, Matrix.of_apply,
    LinearMap.id_apply, mulVec, dotProduct, Frame.block] using h

/-- Arbitrary finite positive-order derivatives, grouped by their first
spatial index. This gives a polynomial, including at k = 0. -/
abbrev DerivativePart (J C : Type) :=
  Fin 3 → Matrix (J × Fin 2) (C × Fin 2) Poly

def jetMatrix (A : Matrix J C ℝ) (D : DerivativePart J C) :
    Matrix (J × Fin 2) (C × Fin 2) Poly :=
  Matrix.of fun i j => MvPolynomial.C (copies A i j) +
    ∑ a, MvPolynomial.X a * D a i j

theorem zero_jet (A : Matrix J C ℝ) (D : DerivativePart J C) :
    (jetMatrix A D).map (ev 0) = copies A := by
  ext i j
  simp [jetMatrix, ev]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]

/-- Start with the same local ADM Hessian in the homogeneous density
and in every spatial jet, with both Fourier components explicit. -/
def ADMJets (D : ADM (J → ℝ) V) (b : J → ℝ) (A : (C → ℝ) →ₗ[ℝ] (J → ℝ))
    (P : DerivativePart J C) (Z : Matrix (J × Fin 2) (I × Fin 2) Poly) :
    JetSymbol (J × Fin 2) (C × Fin 2) (I × Fin 2) where
  P := jetMatrix (coordinates A) P
  Z := Z
  H := copies (Frame.block (hessian D.energy b) LinearMap.id LinearMap.id)
  sym := by rw [copies_transpose, Frame.symmetric_block _ (symmetric D.smooth.contDiffAt)]

variable (D : ADM (J → ℝ) V) (b : J → ℝ) (A : (C → ℝ) →ₗ[ℝ] (J → ℝ))
    (P : DerivativePart J C) (Z : Matrix (J × Fin 2) (I × Fin 2) Poly)

omit [Fintype C] in
theorem zero_kinetic :
    (ADMJets D b A P Z).K.map (ev 0) = copies (kinetic D b A) := by
  rw [JetSymbol.K, Matrix.map_mul, Matrix.map_mul, transpose_map, JetSymbol.eval_G]
  simp only [ADMJets, zero_jet, copies_transpose, copies_mul, pullback, kinetic]

namespace SpatialMomentum.Coordinates
variable (e : Coordinates C)

def paired : (Fin 2 → Tensor) →ₗ[ℝ] (C × Fin 2 → ℝ) where
  toFun x ir := e.read (x ir.2) ir.1
  map_add' := by intro x y; funext i; simp
  map_smul' := by intro a x; funext i; simp

omit [DecidableEq C] in
theorem faithful (x y : Fin 2 → Tensor) (hx : ∀ r, (x r)ᵀ = x r) (hy : ∀ r, (y r)ᵀ = y r)
    (he : e.paired x = e.paired y) : x = y := by
  funext r
  have h : e.read (x r) = e.read (y r) := funext fun i => congrFun he (i,r)
  rw [← e.left _ (hx r), ← e.left _ (hy r), h]

theorem zero_on_pair (x : Fin 2 → Tensor) :
    (ADMJets D b A P Z).K.map (ev 0) *ᵥ e.paired x =
      e.paired (fun r => e.operator (kinetic D b A) (x r)) := by
  rw [zero_kinetic]
  funext ⟨i,r⟩
  rw [copies_apply]
  change _ = e.read (e.write (kinetic D b A *ᵥ e.read (x r))) i
  rw [e.right]
  rfl

end SpatialMomentum.Coordinates

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G}
    [IsInvInvariant μ]

theorem full_polynomial (frames : MomentumFrames μ D.energy b A) (p9 : frames.P9) :
    (ADMJets D b A P Z).K.det ≠ 0 := by
  apply polynomial_det_ne_zero
  rw [zero_kinetic]
  exact copies_unit (frames.full D.smooth.contDiffAt p9)

theorem auxiliary_regular (e : Coordinates C) (rot : RotationData e D b A)
    (frames : MomentumFrames μ D.energy b A) (p9 : frames.P9) :
    ∀ᵐ k : Wave, IsUnit (((basis e.paired).map (ev k))ᵀ *
      (ADMJets D b A P Z).K.map (ev k) * (basis e.paired).map (ev k)).det :=
  regular_of_covariance e.paired _ e.faithful (e.operator (kinetic D b A))
    (fun x _ => e.zero_on_pair D b A P Z x) rot.covariance (spin_injective e frames p9)

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
