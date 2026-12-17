module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMFields
public import FormalizingStuff.CaldeiraLeggettGravity.Decay
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! # Physical Schwartz jets in the regulated cell average -/

@[expose] public noncomputable section
open MeasureTheory
open scoped SchwartzMap LineDeriv
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

variable {d : ℕ}

def axisDeriv (i : Fin 3) (f : 𝓢(Wave, ℝ)) : 𝓢(Wave, ℝ) :=
  ∂_{(Pi.single i 1 : Wave)} f

def spatialJet (a : Order d) (f : 𝓢(Wave, ℝ)) : 𝓢(Wave, ℝ) :=
  (axisDeriv 0)^[a 0] ((axisDeriv 1)^[a 1] ((axisDeriv 2)^[a 2] f))

private theorem axis_coe (i : Fin 3) (n : ℕ) (f : 𝓢(Wave, ℝ)) :
    ⇑((axisDeriv i)^[n] f) = (partialAt i)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    rfl

theorem spatialJet_coe (a : Order d) (f : 𝓢(Wave, ℝ)) :
    ⇑(spatialJet a f) = spatial a f := by
  simp only [spatialJet, spatial, axis_coe]

private theorem integral_axis (i : Fin 3) (n : ℕ) (f : 𝓢(Wave, ℝ)) :
    (∫ x, ((axisDeriv i)^[n] f) x) = if n = 0 then ∫ x, f x else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Function.iterate_succ_apply', ite_eq_right (Nat.succ_ne_zero _)]
    let g := (axisDeriv i)^[n] f
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ : Wave => (1 : ℝ)) (g := ⇑g) (v := Pi.single i 1)
      (by simp) (by simp only [one_mul]; exact (axisDeriv i g).integrable (μ := volume))
      (by simpa using g.integrable (μ := volume)) (fun _ _ => differentiableAt_const _)
      (fun _ _ => g.differentiableAt)
    simpa [axisDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv, g] using h

theorem integral_spatialJet (a : Order d) (f : 𝓢(Wave, ℝ)) :
    (∫ x, spatialJet a f x) = if a = 0 then ∫ x, f x else 0 := by
  have he : a = 0 ↔ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp only [spatialJet, integral_axis, Fin.val_eq_zero_iff, he, ite_and]

/-- Differentiate the constant cell integral in the homogeneous projection.
Only the full-space integral of a positive-order jet vanishes. -/
theorem spatialJet_average {T : Type*} (s : ℝ → Set Wave) (a : Order d)
    (f : T → 𝓢(Wave, ℝ)) :
    Cell.JetAverage volume s (fun t => spatialJet a (f t))
      (fun V t => spatial a (fun _ => ∫ x in s V, f t x) 0) := by
  intro t
  by_cases ha : a = 0
  · left
    intro V
    simp [ha, spatialJet, spatial_constant]
  · right
    simp [spatial_constant, integral_spatialJet, ha]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
