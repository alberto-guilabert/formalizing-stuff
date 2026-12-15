module

public import FormalizingStuff.CaldeiraLeggettGravity.Reduction
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Second variations before and after fixing geometry

The second order term along a curve contains a first derivative of the
action, even if the reference fields are static. In particular the term
in the acceleration of the metric momentum must be accounted for.
-/

@[expose] public section
noncomputable section
open Filter Topology Matrix

namespace FormalizingStuff.CaldeiraLeggettGravity
namespace Variation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def hessian (H : E → ℝ) (b : E) := fderiv ℝ (fderiv ℝ H) b

theorem symmetric {H : E → ℝ} {b : E} (smooth : ContDiffAt ℝ 2 H b) (v w : E) :
    hessian H b v w = hessian H b w v :=
  (smooth.isSymmSndFDerivAt (by simp)).eq v w

theorem derivative_covector {H : E → ℝ} {b v : E} (smooth : ContDiffAt ℝ 2 H b)
    {γ : ℝ → E} (hb : γ 0 = b) (hv : HasDerivAt γ v 0) :
    HasDerivAt (fun t => fderiv ℝ H (γ t)) (hessian H b v) 0 := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ H) b := smooth.fderiv_right (by norm_num)
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv hb.symm

/-- The second derivative along a family, with w the actual acceleration
(twice the coefficient in (15)). -/
theorem along {H : E → ℝ} {b v w : E} (smooth : ContDiffAt ℝ 2 H b)
    {γ γ' : ℝ → E} (hb : γ 0 = b) (hv : γ' 0 = v)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (γ' t) t)
    (hdd : HasDerivAt γ' w 0) :
    deriv (deriv (H ∘ γ)) 0 = hessian H b v v + fderiv ℝ H b w := by
  have hd0 := hd.self_of_nhds
  rw [hv] at hd0
  have h1 := (derivative_covector smooth hb hd0).clm_apply hdd
  rw [hb, hv] at h1
  apply HasDerivAt.deriv
  apply h1.congr_of_eventuallyEq
  have ht : Tendsto γ (𝓝 0) (𝓝 b) := hb ▸ hd0.continuousAt
  filter_upwards [hd, ht.eventually (smooth.eventually (by simp))] with t hγ hH
  exact ((hH.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ).deriv

theorem line {H : E → ℝ} {b : E} (smooth : ContDiffAt ℝ 2 H b) (v : E) :
    deriv (deriv (fun r : ℝ => H (b + r • v))) 0 = hessian H b v v := by
  have d (r : ℝ) : HasDerivAt (fun t : ℝ => b + t • v) v r := by
    simpa using ((hasDerivAt_id' r).smul_const v).const_add b
  simpa only [Function.comp_def, map_zero, add_zero] using
    along smooth (γ := fun t : ℝ => b + t • v) (γ' := fun _ => v)
      (by simp) rfl (Eventually.of_forall d) (hasDerivAt_const (0 : ℝ) v)

/-- Static off-shell invariance of the nonlinear Hamiltonian passes to
the Hessian, including a symmetry obtained by taking a limit first. -/
theorem invariance {H : E → ℝ} {b : E} (smooth : ContDiffAt ℝ 2 H b)
    (x y : E) (inv : ∀ᶠ r in 𝓝 (0 : ℝ), H (b + r • x) = H (b + r • y)) :
    hessian H b x x = hessian H b y y := by
  rw [← line smooth, ← line smooth]
  have h : (fun r : ℝ => H (b + r • x)) =ᶠ[𝓝 0] (fun r => H (b + r • y)) := inv
  exact h.deriv.deriv_eq

/-- Differentiate the *nonlinear* zero velocity condition in a test
momentum direction. No relation between v and the blocks is assumed. -/
theorem velocity_tangent {H : E → ℝ} {b v : E} (smooth : ContDiffAt ℝ 2 H b)
    {γ : ℝ → E} (hb : γ 0 = b) (hv : HasDerivAt γ v 0) (u : E)
    (zero : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ H (γ t) u = 0) :
    hessian H b v u = 0 := by
  have h := (derivative_covector smooth hb hv).clm_apply (hasDerivAt_const (0 : ℝ) u)
  rw [map_zero, add_zero] at h
  exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq zero)

end Variation
end FormalizingStuff.CaldeiraLeggettGravity
