module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMSpatial
public import FormalizingStuff.CaldeiraLeggettGravity.ADMJetSymbol
public import FormalizingStuff.CaldeiraLeggettGravity.PairedParseval
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # The physical spatial derivatives in the real Fourier coordinates -/

@[expose] public noncomputable section
open FourierTransform Matrix MeasureTheory
open scoped SchwartzMap LineDeriv Real
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability RealPacket RealFourier

abbrev Cartesian := EuclideanSpace ℝ (Fin 3)

def cartesianMap : Cartesian ≃L[ℝ] Wave := PiLp.continuousLinearEquiv 2 ℝ _

/-- Mathlib uses cycles per unit length. The ADM polynomial uses angular frequency. -/
def waveMap : Cartesian ≃L[ℝ] Wave :=
  cartesianMap.trans (LinearEquiv.smulOfNeZero ℝ Wave (2 * π)
    (by positivity)).toContinuousLinearEquiv

theorem waveMap_apply (ξ : Cartesian) (i : Fin 3) :
    waveMap ξ i = 2 * π * inner ℝ ξ (EuclideanSpace.single i 1) := by
  rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
  rfl

private theorem integral_cartesian (f : Wave → ℝ) :
    (∫ x, f (cartesianMap x)) = ∫ y, f y := by
  have hp : MeasurePreserving cartesianMap := PiLp.volume_preserving_ofLp (Fin 3)
  exact hp.integral_comp cartesianMap.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

theorem waveMap_jacobian : jacobian waveMap = ((2 * π) ^ 3)⁻¹ := by
  let f := (Set.Icc (0 : Wave) 1).indicator (fun _ => (1 : ℝ))
  have hf : (∫ x, f x) = 1 := by
    simp [f, integral_indicator measurableSet_Icc, Measure.real, Real.volume_Icc_pi]
  have h := integral_wave waveMap f
  change (∫ ξ, f ((2 * π) • cartesianMap ξ)) = _ at h
  rw [integral_cartesian (fun x => f ((2 * π) • x)),
    Measure.integral_comp_smul_of_nonneg volume f (2 * π) (hR := by positivity),
    hf, mul_one, smul_eq_mul, mul_one] at h
  simpa [Wave] using h.symm

def cartesianField : 𝓢(Wave, ℝ) →L[ℝ] 𝓢(Cartesian, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ cartesianMap

def spectrumAt (k : Wave) (f : 𝓢(Wave, ℝ)) : ℂ :=
  𝓕 (embed (cartesianField f)) (waveMap.symm k)

private theorem deriv_embed (u : Cartesian) (f : 𝓢(Cartesian, ℝ)) :
    ∂_{u} (embed f) = embed (∂_{u} f) := by
  ext1 x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change fderiv ℝ (Complex.ofRealCLM ∘ ⇑f) x u = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv]
  rfl

theorem spectrumAt_axis (k : Wave) (f : 𝓢(Wave, ℝ)) (i : Fin 3) :
    spectrumAt k (axisDeriv i f) = Complex.I * k i * spectrumAt k f := by
  let e : Cartesian := EuclideanSpace.single i 1
  have he : cartesianField (axisDeriv i f) = ∂_{e} (cartesianField f) :=
    (SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℝ e cartesianMap f).symm
  have ht : (inner ℝ · e).HasTemperateGrowth := ((innerSL ℝ).flip e).hasTemperateGrowth
  have hk : 2 * π * inner ℝ (waveMap.symm k) e = k i := by
    rw [← waveMap_apply, ContinuousLinearEquiv.apply_symm_apply]
  unfold spectrumAt
  rw [he, ← deriv_embed, SchwartzMap.fourier_lineDerivOp_eq, _root_.smul_apply,
    SchwartzMap.smulLeftCLM_apply ht, ← hk]
  simp only [Complex.real_smul, smul_eq_mul]
  push_cast
  ring

private theorem spectrumAt_iterate (k : Wave) (f : 𝓢(Wave, ℝ)) (i : Fin 3) (n : ℕ) :
    spectrumAt k ((axisDeriv i)^[n] f) = (Complex.I * k i) ^ n * spectrumAt k f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', spectrumAt_axis, ih, pow_succ']
    simp only [mul_assoc]

/-- Every physical jet including order zero, on both real copies. -/
theorem spatialJet_symbol {d : ℕ} (a : Order d) (k : Wave) (f : 𝓢(Wave, ℝ)) :
    coords (spectrumAt k (spatialJet a f)) =
      (multiSymbol a).map (JetSymbol.ev k) *ᵥ coords (spectrumAt k f) := by
  simp only [eval_multi, spatialJet, spectrumAt_iterate, mul_assoc]

/-- All full-field columns of the original ADM jet insertion. -/
theorem jets_amplitude {B : Type} [Fintype B] [DecidableEq B] (d : ℕ)
    (k : Wave) (f : Field B → 𝓢(Wave, ℝ)) :
    amplitude waveMap (fun j : JetIndex B d => cartesianField (spatialJet j.2 (f j.1))) k =
      (allFields B d).map (JetSymbol.ev k) *ᵥ
        amplitude waveMap (fun i => cartesianField (f i)) k := by
  funext ⟨⟨j,a⟩,r⟩
  rw [allFields, symbol_apply]
  exact congrFun (spatialJet_symbol a k (f j)) r

/-- Whole-space jet pairing with the physical polynomial insertion, before
any restriction to a gauge or solution of the momentum constraints. -/
theorem jets_parseval {B : Type} [Fintype B] [DecidableEq B] {d : ℕ}
    (H : Matrix (JetIndex B d) (JetIndex B d) ℝ) (f g : Field B → 𝓢(Wave, ℝ)) :
    (∫ x, jets d (fun y i => f i y) x ⬝ᵥ H *ᵥ jets d (fun y i => g i y) x) =
      jacobian waveMap * ∫ k in halfSpace,
        ((allFields B d).map (JetSymbol.ev k) *ᵥ
          amplitude waveMap (fun i => cartesianField (f i)) k) ⬝ᵥ
        copies H *ᵥ ((allFields B d).map (JetSymbol.ev k) *ᵥ
          amplitude waveMap (fun i => cartesianField (g i)) k) := by
  let F := fun (u : Field B → 𝓢(Wave, ℝ)) (j : JetIndex B d) =>
    cartesianField (spatialJet j.2 (u j.1))
  have h := matrix_parseval waveMap H (F f) (F g)
  unfold F at h
  simp_rw [jets_amplitude] at h
  rw [← h, ← integral_cartesian]
  have he (u : Field B → 𝓢(Wave, ℝ)) (x : Cartesian) :
      jets d (fun y i => u i y) (cartesianMap x) = fun j => F u j x := by
    funext j
    exact congrFun (spatialJet_coe j.2 (u j.1)).symm (cartesianMap x)
  simp_rw [he]
  rfl

variable {B : Type} {d : ℕ}

/-- Fix the multipliers and metric. Only the canonical bath variables
and the gravitational momentum vary. -/
def fixedFields (z : Fields Cartesian (B ⊕ B)) (p : Fields Cartesian (Fin 6)) :
    Field B → 𝓢(Wave, ℝ) :=
  fun i => SchwartzMap.compCLMOfContinuousLinearEquiv ℝ cartesianMap.symm
    (Sum.elim 0 (Sum.elim 0 (Sum.elim p z)) i)

private theorem fixedFields_cartesian (z : Fields Cartesian (B ⊕ B))
    (p : Fields Cartesian (Fin 6)) (i : Field B) :
    cartesianField (fixedFields z p i) = Sum.elim (0 : Fields Cartesian (Fin 4)) (Sum.elim (0 : Fields Cartesian (Fin 6)) (Sum.elim p z)) i := by
  ext1 x
  simp [cartesianField, fixedFields]

variable [Fintype B] [DecidableEq B] (D : Energy B d) (x : State B)

theorem fixedFields_symbol (z : Fields Cartesian (B ⊕ B)) (p : Fields Cartesian (Fin 6))
    (k : Wave) :
    (allFields B d).map (JetSymbol.ev k) *ᵥ
      amplitude waveMap (fun i => cartesianField (fixedFields z p i)) k =
    (fixedSymbol D x).jet k (amplitude waveMap z k) (amplitude waveMap p k) := by
  simp_rw [fixedFields_cartesian]
  rw [JetSymbol.jet, fixed_Z, fixed_P, allFields]
  funext ⟨⟨j,a⟩,r⟩
  rw [Pi.add_apply, symbol_apply, symbol_apply, symbol_apply, ← Pi.add_apply,
    ← mulVec_add]
  congr 2
  funext s
  rcases j with j | j | j | j <;>
    fin_cases s <;> simp [bath, gravity, state, amplitude, embed, coords]

/-- The spatial pairing on the right of LocalModel.Analysis.pairing.
Identifying the derivative of the actual first variation with the left
side still requires the analytic variation argument. -/
theorem fixed_parseval (z u : Fields Cartesian (B ⊕ B)) (v w : Fields Cartesian (Fin 6)) :
    (∫ y, Variation.hessian D.energy (constantJet d x)
      (jets d (fun t i => fixedFields z v i t) y)
      (jets d (fun t i => fixedFields u w i t) y)) =
    jacobian waveMap * ∫ k in halfSpace,
      (fixedSymbol D x).jet k (amplitude waveMap z k) (amplitude waveMap v k) ⬝ᵥ
        (fixedSymbol D x).H *ᵥ
        (fixedSymbol D x).jet k (amplitude waveMap u k) (amplitude waveMap w k) := by
  have h := jets_parseval (Frame.block (Variation.hessian D.energy (constantJet d x))
    LinearMap.id LinearMap.id) (fixedFields z v) (fixedFields u w)
  simp_rw [Frame.pairing, fixedFields_symbol D x] at h
  exact h

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
