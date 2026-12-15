module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Fiducial cells, §§III–IV and Appendix A

Work term by term in a constant-coefficient local quadratic density. Spatial
derivatives of a homogeneous field contribute zero. For those terms the
integral of the localized derivative is a boundary flux. The convergence
argument uses integrability and exhaustion rather than spherical cells.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory

namespace FormalizingStuff.CaldeiraLeggettGravity
namespace Cell

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The constant mode is the actual average in the cell, (36)–(37). -/
theorem centered (f : X → ℝ) (s : Set X) (hf : IntegrableOn f s μ)
    (hv : μ.real s ≠ 0) :
    (∫ x in s, f x - (∫ y in s, f y ∂μ) / μ.real s ∂μ) = 0 := by
  have hfin : μ s ≠ ⊤ := fun h => hv (by simp [measureReal_def, h])
  rw [integral_sub hf (integrableOn_const hfin), setIntegral_const, smul_eq_mul]
  field_simp
  ring

/-- Exhaustion need not be monotone. This also controls the tail (A7). -/
theorem exhaust (s : ℝ → Set X) (hs : ∀ V, MeasurableSet (s V))
    (cover : ∀ x, ∀ᶠ V in atTop, x ∈ s V) (f : X → ℝ) (hf : Integrable f μ) :
    Tendsto (fun V => ∫ x in s V, f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  simp_rw [← integral_indicator (hs _)]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Eventually.of_forall fun V => hf.aestronglyMeasurable.indicator (hs V)
  · exact Eventually.of_forall fun V => Eventually.of_forall fun x =>
      by by_cases hx : x ∈ s V <;> simp [hx]
  · exact hf.norm
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [cover x] with V hV using (Set.indicator_of_mem hV f).symm

/-- A boundary term whose integrand is bounded by C/R⁴ on a surface
of measure at most A R². The parameter R is the spatial scale V^(1/3).
The measure can include the compact time interval. -/
theorem flux (σ : ℝ → Measure X) [∀ R, IsFiniteMeasure (σ R)]
    (f : ℝ → X → ℝ) (C A : ℝ) (hc : 0 ≤ C)
    (area : ∀ R > 0, (σ R).real Set.univ ≤ A * R ^ 2)
    (decay : ∀ R > 0, ∀ᵐ x ∂σ R, ‖f R x‖ ≤ C / R ^ 4) :
    Tendsto (fun R => ∫ x, f R x ∂σ R) atTop (𝓝 0) := by
  have ht : Tendsto (fun R : ℝ => C * A * (R⁻¹)^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C * A)).mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  calc
    _ ≤ C / R ^ 4 * (σ R).real Set.univ := norm_integral_le_of_norm_le_const (decay R hR)
    _ ≤ C / R ^ 4 * (A * R ^ 2) :=
      mul_le_mul_of_nonneg_left (area R hR) (div_nonneg hc (pow_nonneg hR.le _))
    _ = _ := by field_simp

/-- An exact spatial expansion of one monomial in (30). -/
theorem expand (s : Set X) (hfin : μ s ≠ ⊤) (a b : ℝ) (f g : X → ℝ)
    (hf : IntegrableOn f s μ) (hg : IntegrableOn g s μ)
    (hfg : IntegrableOn (fun x => f x * g x) s μ) :
    (∫ x in s, (a + f x) * (b + g x) ∂μ) =
      μ.real s * a * b + a * (∫ x in s, g x ∂μ) + b * (∫ x in s, f x ∂μ) +
        (∫ x in s, f x * g x ∂μ) := by
  have hc : IntegrableOn (fun _ => a * b) s μ := integrableOn_const hfin
  have hm := (show Integrable f (μ.restrict s) from hf).const_mul b
  have hn := (show Integrable g (μ.restrict s) from hg).const_mul a
  simp_rw [show ∀ x, (a + f x) * (b + g x) =
    a * b + a * g x + b * f x + f x * g x from fun x => by ring]
  have h1 : IntegrableOn (fun x => a * b + a * g x) s μ := hc.add hn
  have h2 : IntegrableOn (fun x => a * b + a * g x + b * f x) s μ := h1.add hm
  rw [integral_add h2 hfg, integral_add h1 hm,
    integral_add hc hn, setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_const_mul]
  ring

/-- Termwise (43) at fixed time. A and B are the numerators of the
homogeneous corrections. For an undifferentiated or time differentiated
factor use its cell integral. For a spatial derivative use zero and supply
the zero full-space integral from integration by parts. -/
theorem split (s : ℝ → Set X) (hs : ∀ V, MeasurableSet (s V))
    (cover : ∀ x, ∀ᶠ V in atTop, x ∈ s V) (vol : ∀ V > 0, μ.real (s V) = V)
    (a b : ℝ) (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => f x * g x) μ) (A B : ℝ → ℝ)
    (hA : Tendsto A atTop (𝓝 (∫ x, f x ∂μ))) (hB : Tendsto B atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun V => (∫ x in s V, (a + f x) * (b + g x) ∂μ) -
      (V * (a + A V / V) * (b + B V / V) + (∫ x, f x * g x ∂μ))) atTop (𝓝 0) := by
  have hm := ((exhaust s hs cover g hg).sub hB).const_mul a
  have hn := ((exhaust s hs cover f hf).sub hA).const_mul b
  have hp := (exhaust s hs cover _ hfg).sub_const (∫ x, f x * g x ∂μ)
  have hq := (hA.mul hB).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ht := ((hm.add hn).add hp).sub hq
  simp only [sub_self, mul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  have hfin : μ (s V) ≠ ⊤ := fun h => hV.ne' (by rw [← vol V hV]; simp [measureReal_def, h])
  rw [expand (s V) hfin a b f g hf.integrableOn hg.integrableOn hfg.integrableOn, vol V hV]
  field_simp
  ring

/-- Passing this limit through the time integral under an integrable envelope. -/
theorem time_limit (err : ℝ → X → ℝ) (bound : X → ℝ) (hb : Integrable bound μ)
    (hm : ∀ᶠ V in atTop, AEStronglyMeasurable (err V) μ)
    (he : ∀ᶠ V in atTop, ∀ᵐ t ∂μ, ‖err V t‖ ≤ bound t)
    (ht : ∀ᵐ t ∂μ, Tendsto (fun V => err V t) atTop (𝓝 0)) :
    Tendsto (fun V => ∫ t, err V t ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence
    (f := fun _ => (0 : ℝ)) bound hm he hb ht

/-- Central differences of a quadratic polynomial recover its derivative,
and convergence at ±1 suffices, as in (44). -/
theorem first_variation (err : ℝ → ℝ → ℝ) (a b c : ℝ → ℝ)
    (quad : ∀ V r, err V r = a V * r ^ 2 + b V * r + c V)
    (h : ∀ r, Tendsto (fun V => err V r) atTop (𝓝 0)) :
    (∀ V, HasDerivAt (err V) (b V) 0) ∧ Tendsto b atTop (𝓝 0) := by
  constructor
  · intro V
    rw [funext (quad V)]
    simpa using ((((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul (a V)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (b V))).add_const (c V)
  · have hc := ((h 1).sub (h (-1))).div_const 2
    rw [sub_self, zero_div] at hc
    exact hc.congr' (Eventually.of_forall fun V => by rw [quad, quad]; ring)

/-- A constant density whose extensive contribution vanishes is zero, (47). -/
theorem extensive_zero (a : ℝ) (h : Tendsto (fun V : ℝ => V * a) atTop (𝓝 0)) :
    a = 0 := by
  have hh := h.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [zero_mul] at hh
  apply tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℝ)) (x := a))
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  field_simp

end Cell
end FormalizingStuff.CaldeiraLeggettGravity
