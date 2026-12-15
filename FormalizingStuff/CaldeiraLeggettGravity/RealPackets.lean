module

public import FormalizingStuff.CaldeiraLeggettGravity.Packets
public import FormalizingStuff.CaldeiraLeggettGravity.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.FieldSimp

/-! # Realizing paired Fourier amplitudes by real Schwartz fields

The linear equivalence L converts Mathlib's frequency convention to
the paper's wavevector coordinates. Only separation from the opposite
half-space is needed for the right inverse.
-/

@[expose] public section
noncomputable section
open Matrix Filter MeasureTheory FourierTransform
open scoped SchwartzMap ComplexConjugate
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
namespace RealPacket

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (L : X ≃L[ℝ] Wave)

def embed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : 𝓢(Y, ℝ)) := SchwartzMap.postcompCLM Complex.ofRealCLM f

def half (a b : 𝓢(Wave, ℝ)) : 𝓢(X, ℂ) :=
  (Real.sqrt 2)⁻¹ • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L
    (embed a + Complex.I • embed b))

def reflect (f : 𝓢(X, ℂ)) : 𝓢(X, ℂ) :=
  SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := X)) f)

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem reflect_apply (f : 𝓢(X, ℂ)) (x : X) : reflect f x = conj (f (-x)) := rfl

theorem real_inverse (f : 𝓢(X, ℂ)) (herm : ∀ x, f (-x) = conj (f x)) (x : X) :
    conj (𝓕⁻ f x) = 𝓕⁻ f x := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with y
  rw [inner_neg_left, herm, AddChar.map_neg_eq_inv, Circle.smul_def, Circle.smul_def,
    Circle.coe_inv_eq_conj, smul_eq_mul, smul_eq_mul, map_mul]

def field (a b : 𝓢(Wave, ℝ)) : 𝓢(X, ℝ) :=
  SchwartzMap.postcompCLM Complex.reCLM (𝓕⁻ (half L a b + reflect (half L a b)))

theorem spectrum (a b : 𝓢(Wave, ℝ)) :
    𝓕 (embed (field L a b)) = half L a b + reflect (half L a b) := by
  let f := half L a b + reflect (half L a b)
  have herm (x : X) : f (-x) = conj (f x) := by
    simp only [f, add_apply, reflect_apply, neg_neg, map_add, starRingEnd_self_apply]
    rw [add_comm]
  have h : embed (field L a b) = 𝓕⁻ f := by
    ext1 x
    exact Complex.conj_eq_iff_re.mp (real_inverse f herm x)
  rw [h, fourier_fourierInv_eq]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem half_eq (a b : 𝓢(Wave, ℝ)) (x : X) :
    half L a b x = ((Real.sqrt 2)⁻¹ : ℝ) •
      ((a (L x) : ℂ) + Complex.I * (b (L x) : ℂ)) := rfl

/-- Right inverse to the actual real-coordinate convention of (54)–(57).
Both independent amplitudes are recovered on the entire retained domain. -/
theorem recover {Ω : Set Wave} (separated : ∀ k ∈ Ω, -k ∉ Ω)
    (a b : 𝓢(Wave, ℝ)) (ha : tsupport a ⊆ Ω) (hb : tsupport b ⊆ Ω)
    (k : Wave) (hk : k ∈ Ω) :
    RealFourier.coords (𝓕 (embed (field L a b)) (L.symm k)) = ![a k, b k] := by
  have za : a (-k) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => separated k hk (ha h))
  have zb : b (-k) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => separated k hk (hb h))
  have hs (r : ℝ) : Real.sqrt 2 * (Real.sqrt 2 / 2 * r) = r := by
    rw [← mul_assoc, ← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
    ring
  rw [spectrum, add_apply, reflect_apply, half_eq, half_eq,
    map_neg, L.apply_symm_apply, za, zb]
  simp [RealFourier.coords, Complex.real_smul, hs]

variable {I : Type}

def amplitude (z : I → 𝓢(X, ℝ)) (k : Wave) (i : I × Fin 2) : ℝ :=
  RealFourier.coords (𝓕 (embed (z i.1)) (L.symm k)) i.2

def realize (z : I × Fin 2 → 𝓢(Wave, ℝ)) (i : I) := field L (z (i,0)) (z (i,1))

theorem realize_spec {Ω : Set Wave} (separated : ∀ k ∈ Ω, -k ∉ Ω)
    (z : I × Fin 2 → 𝓢(Wave, ℝ)) (hz : ∀ i, tsupport (z i) ⊆ Ω) (k : Wave) (hk : k ∈ Ω) :
    amplitude L (realize L z) k = JetSymbol.atWave z k := by
  funext ⟨i,j⟩
  unfold amplitude realize
  rw [recover L separated _ _ (hz _) (hz _) k hk]
  fin_cases j <;> rfl

end RealPacket
end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
