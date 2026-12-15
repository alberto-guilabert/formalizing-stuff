module

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Reconstruction of the spatial equation, §VII

The weak formulation is compatible with local terms whose kernels are
derivatives of delta functions. Mathlib uses frequency ν with k = 2πν.
-/

@[expose] public section
noncomputable section
open scoped SchwartzMap Convolution
open TemperedDistribution FourierTransform MeasureTheory Laplacian
namespace FormalizingStuff.CaldeiraLeggettGravity.Position

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Inverse transform of a product, for ordinary Schwartz kernels. -/
theorem convolution (K u : 𝓢(E, ℂ)) (x : E) :
    𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 K) (𝓕 u)) x =
      (K ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x := by
  rw [← SchwartzMap.fourier_convolution, fourierInv_fourier_eq,
    SchwartzMap.convolution_apply]

/-- Inverse transformation in (116) row by row, tested against Schwartz
functions. The inputs A, V and G are the three contracted frequency-space
terms. Time integration is weak, so inverse transformation acts on the test
function and no pointwise spatial kernel is required. -/
theorem reconstruct (A V ξ : 𝓢'(E, ℂ)) (G : ℝ → 𝓢'(E, ℂ)) (t : ℝ)
    (hint : ∀ u : 𝓢(E, ℂ), IntervalIntegrable (fun s => G s u) volume 0 t)
    (law : ∀ u : 𝓢(E, ℂ), A u + V u + (∫ s in (0 : ℝ)..t, G s u) = ξ u)
    (u : 𝓢(E, ℂ)) :
    IntervalIntegrable (fun s => 𝓕⁻ (G s) u) volume 0 t ∧
    𝓕⁻ A u + 𝓕⁻ V u + (∫ s in (0 : ℝ)..t, 𝓕⁻ (G s) u) = 𝓕⁻ ξ u :=
  ⟨hint (𝓕⁻ u), law (𝓕⁻ u)⟩

/-- Multiplication by |k|², including the Fourier convention conversion. -/
def kSquared (u : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  (2 * Real.pi) ^ 2 • fourierMultiplierCLM ℂ (fun ν => Complex.ofReal (‖ν‖ ^ 2)) u

theorem kSquared_eq (u : 𝓢'(E, ℂ)) : kSquared u = -Δ u := by
  rw [kSquared, laplacian_eq_fourierMultiplierCLM, neg_smul, neg_neg]

/-- Vacuum differential operators (118)–(120) after matching. The time
accelerations are separate inputs because only space is transformed. -/
theorem vacuum (κ : ℝ) (φ α V h accφ acch : 𝓢'(E, ℂ)) :
    ((-6 / κ : ℝ) • accφ - (2 / κ : ℝ) • kSquared (φ - α),
      (2 / κ : ℝ) • kSquared φ) =
    ((-6 / κ : ℝ) • accφ + (2 / κ : ℝ) • Δ (φ - α), (-2 / κ : ℝ) • Δ φ) ∧
    -((1 / (2 * κ) : ℝ) • kSquared V) = (1 / (2 * κ) : ℝ) • Δ V ∧
    (1 / (4 * κ) : ℝ) • (acch + kSquared h) = (1 / (4 * κ) : ℝ) • (acch - Δ h) := by
  simp [kSquared_eq, neg_div, sub_eq_add_neg]
  exact (neg_smul (2 / κ : ℝ) (Δ φ)).symm

end FormalizingStuff.CaldeiraLeggettGravity.Position
