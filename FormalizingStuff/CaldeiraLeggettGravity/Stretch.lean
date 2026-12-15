module

public import FormalizingStuff.CaldeiraLeggettGravity.Homogeneous
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-! # A family of spatial diffeomorphisms for Appendix D
The affine path I + rU/2 has the same first jet as exp(rU/2) and is
invertible near zero. This suffices for the derivative of the equations.
-/

@[expose] public section
noncomputable section

open Matrix Filter Topology
open scoped Matrix.Norms.Operator
namespace FormalizingStuff.CaldeiraLeggettGravity

abbrev Spatial := Matrix (Fin 3) (Fin 3) ℝ

def stretch (U : Spatial) (r : ℝ) : Spatial := 1 + (r / 2) • U

@[simp] theorem stretch_zero (U : Spatial) : stretch U 0 = 1 := by simp [stretch]

theorem stretch_deriv (U : Spatial) :
    HasDerivAt (stretch U) ((1 / 2 : ℝ) • U) 0 := by
  exact (((hasDerivAt_id' (0 : ℝ)).div_const 2).smul_const U).const_add 1

theorem stretch_invertible (U : Spatial) :
    ∀ᶠ r in 𝓝 (0 : ℝ), IsUnit (stretch U r) := by
  have hc : Continuous (stretch U) := by unfold stretch; fun_prop
  have hn : (stretch U 0).det ≠ 0 := by simp
  filter_upwards [hc.matrix_det.continuousAt.eventually_ne hn] with r hr
  exact (stretch U r).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hr)

theorem pullback_deriv (U : Spatial) (sym : Uᵀ = U) :
    HasDerivAt (fun r => (stretch U r)ᵀ * stretch U r) U 0 := by
  have hs (r) : (stretch U r)ᵀ = stretch U r := by
    rw [stretch, transpose_add, transpose_one, transpose_smul, sym]
  simp_rw [hs]
  have h := (stretch_deriv U).fun_mul (stretch_deriv U)
  rw [stretch_zero, mul_one, one_mul, ← add_smul,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, one_smul] at h
  exact h

/-- Spatial covariance of the static field equations implies (109).
Coordinates may be the trace coefficient or the five traceless coefficients.
The frame condition is a right inverse for metric coordinates on symmetric
matrices. No tangent or static environmental response is supplied. -/
theorem Sector.vanish_of_covariance {M C B : Type} [Fintype M] [Fintype B] [DecidableEq B]
    (s : Sector M C B) (hq : IsUnit s.EQ.det)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (metric : E →L[ℝ] (M → ℝ)) (bath : E → B → ℝ)
    (coord : Spatial →L[ℝ] (M → ℝ)) (frame : ∀ a, ∃ U : Spatial, Uᵀ = U ∧ coord U = a)
    (act : Spatial → E) (smooth : DifferentiableAt ℝ act 1)
    (eqs : E → (M → ℝ) × (B → ℝ)) (A : E →L[ℝ] (M → ℝ) × (B → ℝ))
    (linearize : HasFDerivAt eqs A (act 1))
    (blocks : ∀ v, A v = (s.V *ᵥ metric v + s.L *ᵥ bath v,
      s.Lᵀ *ᵥ metric v + s.EQ *ᵥ bath v))
    (pullback : ∀ F : Spatial, IsUnit F → metric (act F) = coord (Fᵀ * F))
    (covariant : ∀ F : Spatial, IsUnit F → eqs (act F) = 0) :
    s.effectiveV = 0 := by
  refine s.homogeneous_cancellation hq (act 1) metric bath eqs A linearize blocks ?_
  intro a
  obtain ⟨U, hsym, rfl⟩ := frame a
  have hd := smooth.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (stretch_deriv U) (stretch_zero U).symm
  refine ⟨act ∘ stretch U, _, by simp, hd, ?_, ?_⟩
  · have ha := metric.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    apply ha.unique
    apply (coord.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (pullback_deriv U hsym)).congr_of_eventuallyEq
    filter_upwards [stretch_invertible U] with r hr using pullback _ hr
  · filter_upwards [stretch_invertible U] with r hr using covariant _ hr

end FormalizingStuff.CaldeiraLeggettGravity
