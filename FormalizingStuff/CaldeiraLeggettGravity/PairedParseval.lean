module

public import FormalizingStuff.CaldeiraLeggettGravity.FourierMeasure
public import FormalizingStuff.CaldeiraLeggettGravity.ZeroFrequency

/-! # Parseval in the project's two real coordinates on one half-space -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Matrix
open scoped SchwartzMap ComplexConjugate
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.RealPacket
open RealFourier

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem hermitian (f : 𝓢(X, ℝ)) (ξ : X) :
    𝓕 (embed f) (-ξ) = conj (𝓕 (embed f) ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [inner_neg_right, AddChar.map_neg_eq_inv, Circle.smul_def,
    embed]

private theorem inner_integrable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] (f g : 𝓢(Y, ℂ)) :
    Integrable (fun x => inner ℂ (f x) (g x)) := by
  simp_rw [RCLike.inner_apply']
  exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℂ)
    (SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) f) g).integrable

private theorem parseval_re (f g : 𝓢(X, ℝ)) :
    (∫ x, f x * g x) =
    ∫ ξ, (conj (𝓕 (embed f) ξ) * 𝓕 (embed g) ξ).re := by
  have h := integral_re (inner_integrable (𝓕 (embed f)) (𝓕 (embed g)))
  rw [SchwartzMap.integral_inner_fourier_fourier, ← integral_re
    (inner_integrable (embed f) (embed g))] at h
  simpa [RCLike.inner_apply', embed, mul_comm, Complex.mul_re] using h.symm

variable (L : X ≃L[ℝ] Wave)

/-- Continuous linear transport keeps a Fourier component Schwartz in k. -/
def waveComponent (f : 𝓢(X, ℝ)) : 𝓢(Wave, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L.symm (𝓕 (embed f))

theorem component_neg (f : 𝓢(X, ℝ)) (k : Wave) :
    waveComponent L f (-k) = conj (waveComponent L f k) := by
  change 𝓕 (embed f) (L.symm (-k)) = _
  rw [map_neg, hermitian]
  rfl

theorem paired_parseval (f g : 𝓢(X, ℝ)) :
    (∫ x, f x * g x) = jacobian L * ∫ k in halfSpace,
      coords (waveComponent L f k) ⬝ᵥ coords (waveComponent L g k) := by
  let P := fun k => (conj (waveComponent L f k) * waveComponent L g k).re
  have hi : Integrable P := by
    have h := inner_integrable (waveComponent L f) (waveComponent L g)
    simp_rw [RCLike.inner_apply'] at h
    exact h.re
  have he (k : Wave) : P (-k) = P k := by
    simp [P, component_neg, Complex.mul_re]
  rw [parseval_re]
  have h : (fun ξ => (conj (𝓕 (embed f) ξ) * 𝓕 (embed g) ξ).re) =
      fun ξ => P (L ξ) := by
    funext ξ
    simp [P, waveComponent]
  rw [h, integral_wave L P, integral_even_halfSpace P hi he]
  simp_rw [RealFourier.pairing, integral_const_mul]
  rfl

theorem paired_integrable (f g : 𝓢(X, ℝ)) :
    Integrable (fun k => coords (waveComponent L f k) ⬝ᵥ coords (waveComponent L g k)) := by
  simp_rw [RealFourier.pairing]
  have h := inner_integrable (waveComponent L f) (waveComponent L g)
  simp_rw [RCLike.inner_apply'] at h
  exact h.re.const_mul _

variable {J : Type} [Fintype J]

private theorem expand_copies (H : Matrix J J ℝ) (u v : J × Fin 2 → ℝ) :
    u ⬝ᵥ copies H *ᵥ v =
      ∑ i, ∑ j, H i j * ((fun r => u (i,r)) ⬝ᵥ (fun r => v (j,r))) := by
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [copies_apply]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _

/-- The constant jet Hessian acts on each real copy. No symmetry or
positivity of the matrix is needed for this bilinear formula. -/
theorem matrix_parseval (H : Matrix J J ℝ) (f g : J → 𝓢(X, ℝ)) :
    (∫ x, (fun i => f i x) ⬝ᵥ H *ᵥ (fun j => g j x)) =
      jacobian L * ∫ k in halfSpace, amplitude L f k ⬝ᵥ copies H *ᵥ amplitude L g k := by
  let p := fun i j (x : X) => H i j * (f i x * g j x)
  let q := fun i j (k : Wave) => H i j *
    (coords (waveComponent L (f i) k) ⬝ᵥ coords (waveComponent L (g j) k))
  have hp (i j) : Integrable (p i j) :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) (f i) (g j)).integrable.const_mul _
  have hq (i j) : IntegrableOn (q i j) halfSpace :=
    ((paired_integrable L (f i) (g j)).const_mul _).integrableOn
  have he (x : X) : (fun i => f i x) ⬝ᵥ H *ᵥ (fun j => g j x) = ∑ i, ∑ j, p i j x := by
    simp only [mulVec, dotProduct, Finset.mul_sum, p]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [he, expand_copies]
  change (∫ x, ∑ i, ∑ j, p i j x) = jacobian L * ∫ k in halfSpace, ∑ i, ∑ j, q i j k
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hp i j)),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hq i j)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hp i j), integral_finsetSum _ (fun j _ => hq i j),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold p q
  rw [integral_const_mul, paired_parseval L, integral_const_mul, mul_left_comm]

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.RealPacket
