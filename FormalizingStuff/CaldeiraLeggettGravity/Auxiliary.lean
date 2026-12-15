module

public import FormalizingStuff.CaldeiraLeggettGravity.Hessian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Eliminating metric momenta with no remaining coordinate velocity

In a gauge-fixed chart some spatial metric coordinates have been set to
zero. The corresponding momenta still have Euler equations. Consequently
the Hessian must be pulled back to their stationary graph.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity
namespace Auxiliary

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype U] [DecidableEq U]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (A : (U → ℝ) →ₗ[ℝ] E)

def gradient : E →ₗ[ℝ] (U → ℝ) where
  toFun x i := G (A (Pi.single i 1)) x
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp

def correction : E →ₗ[ℝ] (U → ℝ) :=
  -(Frame.block G A A)⁻¹.mulVecLin.comp (gradient G A)

def eliminate : E →ₗ[ℝ] E := LinearMap.id + A.comp (correction G A)

theorem eval (x : E) : eliminate G A x = x + A (correction G A x) := rfl

theorem test (x : E) (u : U → ℝ) :
    G (A u) x = u ⬝ᵥ gradient G A x := by
  have hu : u = ∑ i, u i • Pi.single i (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = G (A (∑ i, u i • Pi.single i 1)) x := by rw [← hu]
    _ = _ := by
      rw [map_sum, map_sum, sum_apply]
      simp [dotProduct, gradient]

/-- Solve the auxiliary velocity equations, with no sign restriction on
the quadratic block. -/
theorem stationary_iff (hk : IsUnit (Frame.block G A A).det) (x : E) (w : U → ℝ) :
    (∀ u, G (A u) (x + A w) = 0) ↔ w = correction G A x := by
  let K := Frame.block G A A
  have reform (u) : G (A u) (x + A w) = u ⬝ᵥ (gradient G A x + K *ᵥ w) := by
    rw [map_add, test G A x, ← Frame.pairing G A A, dotProduct_add]
  constructor
  · intro h
    have he : gradient G A x + K *ᵥ w = 0 := by
      funext i
      rw [← single_one_dotProduct i (gradient G A x + K *ᵥ w), ← reform, h]
      rfl
    have hh := congrArg (fun v => K⁻¹ *ᵥ v) he
    rw [mulVec_add, mulVec_mulVec, nonsing_inv_mul K hk, one_mulVec, mulVec_zero] at hh
    exact eq_neg_of_add_eq_zero_right hh
  · rintro rfl u
    rw [reform]
    change u ⬝ᵥ (gradient G A x + K *ᵥ (-(K⁻¹ *ᵥ gradient G A x))) = 0
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv K hk, one_mulVec, add_neg_cancel, dotProduct_zero]

theorem stationary (hk : IsUnit (Frame.block G A A).det) (x : E) (u : U → ℝ) :
    G (A u) (eliminate G A x) = 0 := (stationary_iff G A hk x _).mpr rfl u

/-- The term lost by simply deleting the momentum rows. -/
theorem value (sym : ∀ x y, G x y = G y x)
    (hk : IsUnit (Frame.block G A A).det) (x : E) :
    G (eliminate G A x) (eliminate G A x) =
      G x x - gradient G A x ⬝ᵥ (Frame.block G A A)⁻¹ *ᵥ gradient G A x := by
  have h : G (eliminate G A x) (A (correction G A x)) = 0 := by
    rw [sym, stationary G A hk]
  calc
    _ = G (eliminate G A x) x := by
      rw [eval G A x] at h ⊢
      rw [map_add (G _), h, add_zero]
    _ = _ := by
      rw [eval, map_add, add_apply, test]
      change G x x + (-((Frame.block G A A)⁻¹ *ᵥ gradient G A x)) ⬝ᵥ gradient G A x = _
      rw [neg_dotProduct, dotProduct_comm, sub_eq_add_neg]

/-- A direction annihilated by the auxiliary kinetic block can prevent
stationarity even if the retained kinetic block is invertible. -/
theorem obstruction (x : E) (u : U → ℝ)
    (ker : ∀ w, u ⬝ᵥ Frame.block G A A *ᵥ w = 0)
    (load : G (A u) x ≠ 0) : ¬ ∃ w, ∀ v, G (A v) (x + A w) = 0 := by
  rintro ⟨w,h⟩
  have he := h u
  rw [map_add, ← Frame.pairing G A A, ker, add_zero] at he
  exact load he

end Auxiliary
end FormalizingStuff.CaldeiraLeggettGravity
