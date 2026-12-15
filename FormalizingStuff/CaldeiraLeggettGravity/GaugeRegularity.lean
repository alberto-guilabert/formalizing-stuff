module

public import FormalizingStuff.CaldeiraLeggettGravity.JetSymbol
public import FormalizingStuff.CaldeiraLeggettGravity.Auxiliary
import Mathlib.Topology.Instances.Matrix

/-! # Generic regularity of a discarded momentum block

A polynomial basis of the longitudinal momentum directions may collapse
at k = 0. Check only its direction on one ray against the homogeneous
kinetic form. No assumption of definiteness at nonzero k is needed.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology MeasureTheory
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
open JetSymbol

variable {C U : Type} [Fintype C] [Fintype U] [DecidableEq U]

omit [Fintype U] [DecidableEq U] in
theorem polynomial_det_ne_zero [DecidableEq C] (K : Matrix C C Poly)
    (zero : IsUnit (K.map (ev 0)).det) : K.det ≠ 0 := by
  have h : ev 0 K.det ≠ 0 := by rw [RingHom.map_det]; exact zero.ne_zero
  exact fun e => h (e ▸ map_zero _)

/-- For example, the omitted directions may lie in a single nondegenerate
spin-2 eigenspace at zero wavevector. The eigenvalue can have either sign. -/
theorem restriction_unit (K : Matrix C C ℝ) (A : Matrix C U ℝ)
    (inj : Function.Injective A.mulVec) {c : ℝ} (hc : c ≠ 0)
    (acts : ∀ v, K *ᵥ (A *ᵥ v) = c • (A *ᵥ v)) :
    IsUnit (Aᵀ * K * A).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  have z : (Aᵀ * K * A) *ᵥ (v - w) = 0 := by rw [mulVec_sub, h, sub_self]
  have he : (v - w) ⬝ᵥ (Aᵀ * K * A) *ᵥ (v - w) = 0 := by rw [z, dotProduct_zero]
  rw [← mulVec_mulVec, ← mulVec_mulVec, acts, dotProduct_transpose_mulVec,
    smul_dotProduct, smul_eq_mul] at he
  have hz := dotProduct_self_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hc)
  rw [mulVec_sub] at hz
  exact inj (sub_eq_zero.mp hz)

/-- A single regular limiting direction certifies invertibility almost
everywhere. Scaling the discarded coordinates by t cancels only away
from the origin. -/
theorem regular_on_ray (K : Matrix C C Poly) (P : Matrix C U Poly) (e : Wave)
    (ray : ∀ t : ℝ, P.map (ev (t • e)) = t • P.map (ev e))
    (initial : IsUnit ((P.map (ev e))ᵀ * K.map (ev 0) * P.map (ev e)).det) :
    ∀ᵐ k : Wave, IsUnit ((P.map (ev k))ᵀ * K.map (ev k) * P.map (ev k)).det := by
  let A := P.map (ev e)
  let B := fun t : ℝ => Aᵀ * K.map (ev (t • e)) * A
  let Q := Pᵀ * K * P
  have hd (k) : ev k Q.det = ((P.map (ev k))ᵀ * K.map (ev k) * P.map (ev k)).det := by
    rw [RingHom.map_det]
    change (Q.map (ev k)).det = _
    rw [show Q = Pᵀ * K * P from rfl, Matrix.map_mul, Matrix.map_mul, transpose_map]
  have cont : Continuous (fun t : ℝ => K.map (ev (t • e))) := by
    apply continuous_matrix
    intro i j
    exact (MvPolynomial.continuous_eval (K i j)).comp (continuous_id.smul continuous_const)
  have cb : Continuous B := (continuous_const.matrix_mul cont).matrix_mul continuous_const
  have h0 : (B 0).det ≠ 0 := by simpa [B,A] using initial.ne_zero
  have near : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (B t).det ≠ 0 :=
    (cb.matrix_det.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hb⟩ := ((show ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0 from self_mem_nhdsWithin).and near).exists
  have nz : Q.det ≠ 0 := by
    intro he
    have hn : ev (t • e) Q.det = 0 := by rw [he, map_zero]
    rw [hd, ray, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      det_smul, det_smul] at hn
    exact (mul_ne_zero (pow_ne_zero _ ht) (mul_ne_zero (pow_ne_zero _ ht) hb)) hn
  filter_upwards [polynomial_nonzero_ae Q.det nz] with k hk
  rw [← hd]
  exact isUnit_iff_ne_zero.mpr hk

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
