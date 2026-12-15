module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Decoupling by spatial symmetry, §§IV and VI.A and Appendix B

The normalized real character includes the factor d/δ. Orthogonality of
the isotypic projectors is the representation-theoretic input (B3).
Neither positivity nor nondegeneracy of the action pairing is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace FormalizingStuff.CaldeiraLeggettGravity
variable {G E F : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure G)

def project (ρ : G → E → E) (χ : G → ℝ) (x : E) : E :=
  ∫ g, χ g • ρ g x ∂μ

omit [Group G] in
/-- Time reversal commutes with the real character projectors, (89). -/
theorem project_commutes (ρ : G → E → E) (χ : G → ℝ) (T : E →L[ℝ] E)
    (comm : ∀ g x, T (ρ g x) = ρ g (T x)) (x : E)
    (hi : Integrable (fun g => χ g • ρ g x) μ) :
    T (project μ ρ χ x) = project μ ρ χ (T x) := by
  unfold project
  rw [← T.integral_comp_comm hi]
  simp only [map_smul, comm]

/-- Self-adjointness of the character integral for an invariant pairing. -/
theorem project_adjoint [MeasurableInv G] [IsInvInvariant μ]
    (ρ : G → E → E) (χ : G → ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hinv : ∀ g x y, B (ρ g x) y = B x (ρ g⁻¹ y))
    (real_char : ∀ g, χ g⁻¹ = χ g)
    (hi : ∀ x, Integrable (fun g => χ g • ρ g x) μ)
    (x y : E) : B (project μ ρ χ x) y = B x (project μ ρ χ y) := by
  change B.flip y (∫ g, χ g • ρ g x ∂μ) = B x (∫ g, χ g • ρ g y ∂μ)
  rw [← (B.flip y).integral_comp_comm (hi x), ← (B x).integral_comp_comm (hi y),
    ← integral_inv_eq_self (fun g => B x (χ g • ρ g y)) μ]
  simp only [ContinuousLinearMap.flip_apply, map_smul, hinv, real_char]

/-- Different spin or helicity components cannot mix in the invariant
bilinear form, (B4). Invariance is written with the inverse action on y. -/
theorem no_mixing [MeasurableInv G] [IsInvInvariant μ]
    (ρ : G → E → E) (χ : G → ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hinv : ∀ g x y, B (ρ g x) y = B x (ρ g⁻¹ y))
    (real_char : ∀ g, χ g⁻¹ = χ g)
    (hi : ∀ x, Integrable (fun g => χ g • ρ g x) μ)
    (x y : E) (orth : project μ ρ χ y = 0) :
    B (project μ ρ χ x) y = 0 := by
  rw [project_adjoint μ ρ χ B hinv real_char hi, orth, map_zero]

omit [CompleteSpace E] in
/-- The averaged graph intertwines the triangular representation (B10).
The cocycle is precisely the lower left block of the group law. -/
theorem averaged_graph [MeasurableMul G] [IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (A : G → E ≃L[ℝ] E) (B : G → F →L[ℝ] F) (C : G → E →L[ℝ] F)
    (ha : ∀ g h x, A (g * h) x = A g (A h x))
    (hc : ∀ g h x, C (g * h) x = C g (A h x) + B g (C h x))
    (hi : ∀ x, Integrable (fun h => C h ((A h).symm x)) μ) (g : G) (x : E) :
    (∫ h, C h ((A h).symm (A g x)) ∂μ) =
      C g x + B g (∫ h, C h ((A h).symm x) ∂μ) := by
  have act (h : G) : (A (g * h)).symm (A g x) = (A h).symm x := by
    apply (A (g * h)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, ha, ContinuousLinearEquiv.apply_symm_apply]
  rw [← integral_mul_left_eq_self (μ := μ) (fun h => C h ((A h).symm (A g x))) g]
  simp only [act, hc, ContinuousLinearEquiv.apply_symm_apply]
  rw [integral_add (integrable_const _) ((B g).integrable_comp (hi x)),
    integral_const, probReal_univ, one_smul, (B g).integral_comp_comm (hi x)]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CompleteSpace F] in
/-- The environmental coordinate in (B12) now transforms independently. -/
theorem graph_shift (A : E → E) (B : F →L[ℝ] F) (C L : E → F)
    (graph : ∀ x, L (A x) = C x + B (L x)) (x : E) (q : F) :
    C x + B q - L (A x) = B (q - L x) := by
  rw [graph, map_sub]
  abel

omit [CompleteSpace E] in
/-- Polarization turns quadratic invariance into (49) and (62). -/
theorem polarize_invariance (B : E →L[ℝ] E →L[ℝ] ℝ) (sym : ∀ x y, B x y = B y x)
    (R : E ≃L[ℝ] E) (inv : ∀ x, B (R x) (R x) = B x x) (x y : E) :
    B (R x) y = B x (R.symm y) := by
  have h := inv (x + R.symm y)
  rw [map_add, R.apply_symm_apply, map_add, map_add, map_add, map_add,
    add_apply, add_apply,
    add_apply, add_apply,
    sym y (R x), sym (R.symm y) x] at h
  have hy := inv (R.symm y)
  rw [R.apply_symm_apply] at hy
  linarith only [h, inv x, hy]

omit [CompleteSpace E] in
/-- Once the spin or helicity components are orthogonal, their action adds. -/
theorem action_split {I : Type*} [Fintype I] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) (part : I → E) (decomp : x = ∑ i, part i)
    (orth : ∀ i j, i ≠ j → B (part i) (part j) = 0) :
    B x x = ∑ i, B (part i) (part i) := by
  classical
  rw [decomp, _root_.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.map_sum, sum_apply]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    (fun j _ hj => orth j i hj)

end FormalizingStuff.CaldeiraLeggettGravity
