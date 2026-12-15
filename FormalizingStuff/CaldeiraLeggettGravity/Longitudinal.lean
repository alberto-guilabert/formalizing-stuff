module

public import FormalizingStuff.CaldeiraLeggettGravity.GaugeRegularity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Spatial metric momenta at nonzero wavevector, (67)–(70)

Separate the trace and TT directions from the trace-free longitudinal
momenta without choosing transverse polarizations.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
namespace SpatialMomentum

abbrev Tensor := Matrix (Fin 3) (Fin 3) ℝ

def longitudinal (k v : Wave) : Tensor :=
  vecMulVec k v + vecMulVec v k - (2 / 3 * (k ⬝ᵥ v)) • (1 : Tensor)

theorem symmetric (k v : Wave) : (longitudinal k v)ᵀ = longitudinal k v := by
  simp [longitudinal, add_comm]

theorem traceless (k v : Wave) : (longitudinal k v).trace = 0 := by
  simp [longitudinal, trace, dotProduct, vecMulVec, Fin.sum_univ_succ]
  ring

/-- The longitudinal map followed by divergence has two nonzero
eigenvalues for nonzero k. -/
theorem divergence (k v : Wave) :
    longitudinal k v *ᵥ k = (k ⬝ᵥ k) • v + ((k ⬝ᵥ v) / 3) • k := by
  rw [longitudinal, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, dotProduct_comm v k]
  funext i
  simp
  ring

def solve (k b : Wave) :=
  (k ⬝ᵥ k)⁻¹ • (b - ((k ⬝ᵥ b) / (4 * (k ⬝ᵥ k))) • k)

theorem right_inverse {k : Wave} (hk : k ≠ 0) (b : Wave) :
    longitudinal k (solve k b) *ᵥ k = b := by
  have hn := mt dotProduct_self_eq_zero.mp hk
  rw [divergence, solve, dotProduct_smul, dotProduct_sub, dotProduct_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

theorem left_inverse {k : Wave} (hk : k ≠ 0) (v : Wave) :
    solve k (longitudinal k v *ᵥ k) = v := by
  have hn := mt dotProduct_self_eq_zero.mp hk
  rw [divergence, solve, dotProduct_add, dotProduct_smul, dotProduct_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

theorem injective {k : Wave} (hk : k ≠ 0) : Function.Injective (longitudinal k) := by
  intro v w e
  simpa only [left_inverse hk] using congrArg (fun x => solve k (x *ᵥ k)) e

/-- Complete decomposition, in one real Fourier component. -/
theorem split {k : Wave} (hk : k ≠ 0) (A : Tensor) (sym : Aᵀ = A) :
    ∃ (t : ℝ) (v : Wave) (B : Tensor),
      A = t • (1 : Tensor) + longitudinal k v + B ∧
      Bᵀ = B ∧ B.trace = 0 ∧ B *ᵥ k = 0 := by
  let t := A.trace / 3
  let R := A - t • (1 : Tensor)
  let v := solve k (R *ᵥ k)
  refine ⟨t, v, R - longitudinal k v, ?_, ?_, ?_, ?_⟩
  · unfold R
    abel
  · simp [R, sym, symmetric]
  · rw [trace_sub, traceless, sub_zero]
    simp [R, t, trace_sub, trace_smul]
  · rw [sub_mulVec, right_inverse hk, sub_self]

/-- These omitted momenta pair to zero against both retained kinds of
spatial velocity, the trace and the transverse-traceless tensor. -/
theorem orthogonal (k v : Wave) (B : Tensor) (sym : Bᵀ = B) (tr : B.trace = 0)
    (transverse : B *ᵥ k = 0) (t : ℝ) :
    (longitudinal k v * (t • (1 : Tensor) + B)).trace = 0 := by
  have zero : v ⬝ᵥ B *ᵥ k = 0 := by rw [transverse, dotProduct_zero]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
    traceless, smul_zero, zero_add, longitudinal, Matrix.sub_mul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_add,
    trace_smul, tr, smul_zero, sub_zero]
  have hv (u w : Wave) : (vecMulVec u w * B).trace = w ⬝ᵥ B *ᵥ u := by
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct,
      mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hv, hv, zero, symmetric_pairing sym k v, zero, add_zero]


abbrev LongIndex := Fin 3 × Fin 2

/-- Independent real and imaginary longitudinal directions. -/
def pair : Wave →ₗ[ℝ] (LongIndex → ℝ) →ₗ[ℝ] (Fin 2 → Tensor) where
  toFun k :=
    { toFun := fun v r => longitudinal k (fun i => v (i,r))
      map_add' := by
        intro v w
        ext r i j
        simp [longitudinal, vecMulVec_apply, dotProduct, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro a v
        ext r i j
        simp [longitudinal, vecMulVec_apply, dotProduct, ← mul_assoc, Fin.sum_univ_succ]
        ring }
  map_add' := by
    intro v w
    ext z r i j
    simp [longitudinal, vecMulVec_apply, dotProduct, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' := by
    intro a v
    ext z r i j
    simp [longitudinal, vecMulVec_apply, dotProduct, Fin.sum_univ_succ]
    ring

theorem pair_injective {k : Wave} (hk : k ≠ 0) : Function.Injective (pair k) := by
  intro x y he
  funext ⟨i,r⟩
  have hr : longitudinal k (fun j => x (j,r)) = longitudinal k (fun j => y (j,r)) :=
    congrFun he r
  exact congrFun (injective hk hr) i

variable {C : Type} [Fintype C] (encode : (Fin 2 → Tensor) →ₗ[ℝ] (C → ℝ))

/-- Use any linear choice of coordinates for the two symmetric tensors.
This polynomial matrix is chosen before normalizing polarizations. -/
def basis : Matrix C LongIndex Poly :=
  Matrix.of fun i j => ∑ a : Fin 3, MvPolynomial.X a *
    MvPolynomial.C (encode (pair (Pi.single a 1) (Pi.single j 1)) i)

omit [Fintype C] in
theorem eval_basis (k : Wave) (v : LongIndex → ℝ) :
    (basis encode).map (JetSymbol.ev k) *ᵥ v = encode (pair k v) := by
  have hk : k = ∑ a, k a • Pi.single a (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ a, v a • Pi.single a (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h (j : LongIndex) :
      (basis encode).map (JetSymbol.ev k) *ᵥ Pi.single j 1 = encode (pair k (Pi.single j 1)) := by
    funext i
    rw [mulVec_apply, dotProduct_single_one]
    change (basis encode).map (JetSymbol.ev k) i j = _
    conv_rhs => rw [hk]
    simp only [basis, Matrix.map_apply, of_apply, JetSymbol.ev, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hv, mulVec_sum]
  simp only [mulVec_smul, h, map_sum, map_smul]

/-- A nonzero scalar kinetic action on trace-free homogeneous tensors
suffices for generic regularity of the auxiliary block. Injectivity of the
encoding is needed only on symmetric pairs. -/
theorem regular (K : Matrix C C Poly)
    (faithful : ∀ x y : Fin 2 → Tensor, (∀ r, (x r)ᵀ = x r) →
      (∀ r, (y r)ᵀ = y r) → encode x = encode y → x = y)
    {c : ℝ} (hc : c ≠ 0)
    (spin2 : ∀ x : Fin 2 → Tensor, (∀ r, (x r)ᵀ = x r) → (∀ r, (x r).trace = 0) →
      K.map (JetSymbol.ev 0) *ᵥ encode x = c • encode x) :
    ∀ᵐ k : Wave, IsUnit (((basis encode).map (JetSymbol.ev k))ᵀ * K.map (JetSymbol.ev k) *
      (basis encode).map (JetSymbol.ev k)).det := by
  let e : Wave := Pi.single 0 1
  have he : e ≠ 0 := by simp [e]
  apply regular_on_ray K (basis encode) e
  · intro t
    apply Matrix.mulVec_injective
    funext v
    rw [eval_basis, smul_mulVec, eval_basis, map_smul, LinearMap.smul_apply, map_smul]
  · apply restriction_unit _ _ _ hc
    · intro v
      rw [eval_basis]
      exact spin2 _ (fun r => symmetric _ _) (fun r => traceless _ _)
    · intro x y h
      rw [eval_basis, eval_basis] at h
      exact pair_injective he (faithful _ _ (fun r => symmetric _ _) (fun r => symmetric _ _) h)

end SpatialMomentum
end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
