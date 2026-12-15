module

public import FormalizingStuff.CaldeiraLeggettGravity.Hamiltonian
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Spatial covariance and the static response, Appendix D

Use the original coordinates so that the infinitesimal environmental
displacement need not be known in the normal-mode basis. The domain of
the field equations may include spectator fields and momenta. -/

@[expose] public section
noncomputable section
open Matrix Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity

variable {M B C : Type} [Fintype M] [Fintype B] [DecidableEq B]

namespace Sector

variable (s : Sector M C B)

/-- An infinitesimal static solution is annihilated by the Schur complement. -/
theorem static_response (hq : IsUnit s.EQ.det) (a : M → ℝ) (b : B → ℝ)
    (hg : s.V *ᵥ a + s.L *ᵥ b = 0) (hb : s.Lᵀ *ᵥ a + s.EQ *ᵥ b = 0) :
    b = -(s.EQ⁻¹ *ᵥ s.Lᵀ *ᵥ a) ∧ s.effectiveV *ᵥ a = 0 := by
  have he : b = -(s.EQ⁻¹ *ᵥ s.Lᵀ *ᵥ a) := by
    have hh := congrArg (fun w => s.EQ⁻¹ *ᵥ w) hb
    rw [mulVec_add, mulVec_mulVec b, nonsing_inv_mul _ hq, one_mulVec, mulVec_zero] at hh
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hh)
  rw [he, mulVec_neg, ← sub_eq_add_neg] at hg
  exact ⟨he, by rw [effectiveV, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hg]⟩

/-- (D1) to (109). The physical input is a differentiable orbit of exact
solutions for each spatial stretch. Only its metric projection is prescribed.
The two block formulas specify the derivative of the static equations at
the background, independently of the chosen orbits. -/
theorem homogeneous_cancellation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hq : IsUnit s.EQ.det) (background : E)
    (metric : E → M → ℝ) (bath : E → B → ℝ)
    (eqs : E → (M → ℝ) × (B → ℝ)) (A : E →L[ℝ] (M → ℝ) × (B → ℝ))
    (linearize : HasFDerivAt eqs A background)
    (blocks : ∀ v, A v = (s.V *ᵥ metric v + s.L *ᵥ bath v,
      s.Lᵀ *ᵥ metric v + s.EQ *ᵥ bath v))
    (orbit : ∀ a, ∃ (curve : ℝ → E) (v : E), curve 0 = background ∧
      HasDerivAt curve v 0 ∧ metric v = a ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), eqs (curve r) = 0) :
    s.effectiveV = 0 := by
  apply Matrix.mulVec_injective
  funext a
  obtain ⟨curve, v, h0, hd, rfl, hsol⟩ := orbit a
  rw [← h0] at linearize
  have tangent := linearize.comp_hasDerivAt (0 : ℝ) hd
  have hz : A v = 0 := tangent.unique
    ((hasDerivAt_const (0 : ℝ) (0 : (M → ℝ) × (B → ℝ))).congr_of_eventuallyEq hsol)
  rw [blocks] at hz
  rw [zero_mulVec]
  exact (s.static_response hq (metric v) (bath v)
    (congrArg Prod.fst hz) (congrArg Prod.snd hz)).2

omit [Fintype M] in
/-- Vacuum matching is a choice of counterterms in (108). -/
theorem match_iff (V₀ : Matrix M M ℝ) :
    s.effectiveV = V₀ ↔ s.V = V₀ + s.L * s.EQ⁻¹ * s.Lᵀ :=
  sub_eq_iff_eq_add

end Sector

omit [DecidableEq B] in
/-- The same static calculation in the oscillator basis (D2). -/
theorem static_modes [DecidableEq M] (K V : Matrix M M ℝ) (c : Matrix M B ℝ)
    (ω : B → ℝ) (hω : ∀ j, ω j ≠ 0) (hK : IsUnit K)
    (a mom : M → ℝ) (b p : B → ℝ) (dh : K *ᵥ mom = 0) (dx : p = 0)
    (dmom : -(V *ᵥ a) + c *ᵥ (fun j => b j - (cᵀ *ᵥ a) j / ω j ^ 2) = 0)
    (dp : ∀ j, -(ω j ^ 2) * b j + (cᵀ *ᵥ a) j = 0) :
    mom = 0 ∧ p = 0 ∧ (∀ j, b j = (cᵀ *ᵥ a) j / ω j ^ 2) ∧ V *ᵥ a = 0 := by
  have hb (j) : b j = (cᵀ *ᵥ a) j / ω j ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 (hω j))).mpr
    linarith only [dp j]
  have hzero : (fun j => b j - (cᵀ *ᵥ a) j / ω j ^ 2) = 0 :=
    funext fun j => sub_eq_zero.mpr (hb j)
  rw [hzero, mulVec_zero, add_zero, neg_eq_zero] at dmom
  exact ⟨Matrix.mulVec_injective_of_isUnit hK (by rw [dh, mulVec_zero]), dx, hb, dmom⟩

end FormalizingStuff.CaldeiraLeggettGravity
