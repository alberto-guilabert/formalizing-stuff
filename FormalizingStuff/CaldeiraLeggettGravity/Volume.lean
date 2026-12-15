module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # The homogeneous infinite-volume limit, §VIII.D

The Schrödinger identification, the linear solution coefficients in (146),
strong continuity, and the spectral interpretation of Weyl expectations are
inputs. The limit runs through all positive real volumes tending to infinity.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction

namespace FormalizingStuff.CaldeiraLeggettGravity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H]

/-- Strong convergence in (148), at any pair of fixed Weyl parameters.
Here W already acts on the chosen vector ψ. -/
theorem weyl_limit (W : E × E → H) (hW : Continuous W) (a b : E) :
    Tendsto (fun V : ℝ => W (a, V⁻¹ • b)) atTop (𝓝 (W (a, 0))) := by
  have hb : Tendsto (fun V : ℝ => V⁻¹ • b) atTop (𝓝 (0 : E)) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := b))
  exact (hW.tendsto (a, 0)).comp (tendsto_const_nhds.prodMk_nhds hb)

variable [InnerProductSpace ℂ H]

/-- The identification of measurement laws is required only at positive
volumes. No uniformity in the Fourier parameter or in time is assumed. -/
theorem measurement_limit (W : E × E → H) (hW : Continuous W)
    (ψ : H) (a b : ℝ → E) (μ : ℝ → ProbabilityMeasure ℝ) (μLim : ProbabilityMeasure ℝ)
    (hμ : ∀ V > 0, ∀ k, charFun (μ V) k = inner ℂ ψ (W (a k, V⁻¹ • b k)))
    (hLim : ∀ k, charFun μLim k = inner ℂ ψ (W (a k, 0))) :
    Tendsto μ atTop (𝓝 μLim) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro V hV
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro k
  rw [hLim k]
  have hw := (weyl_limit W hW (a k) (b k)).comp hV
  apply ((tendsto_const_nhds (x := ψ)).inner hw).congr'
  filter_upwards [hV.eventually (eventually_gt_atTop 0)] with n hn
  exact (hμ (V n) hn k).symm

/-- Equation (149) for every real bounded continuous function. -/
theorem observable_limit (W : E × E → H) (hW : Continuous W)
    (ψ : H) (a b : ℝ → E) (μ : ℝ → ProbabilityMeasure ℝ) (μLim : ProbabilityMeasure ℝ)
    (hμ : ∀ V > 0, ∀ k, charFun (μ V) k = inner ℂ ψ (W (a k, V⁻¹ • b k)))
    (hLim : ∀ k, charFun μLim k = inner ℂ ψ (W (a k, 0))) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun V => ∫ x, F x ∂(μ V : Measure ℝ)) atTop
      (𝓝 (∫ x, F x ∂(μLim : Measure ℝ))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (measurement_limit W hW ψ a b μ μLim hμ hLim) F

end FormalizingStuff.CaldeiraLeggettGravity
