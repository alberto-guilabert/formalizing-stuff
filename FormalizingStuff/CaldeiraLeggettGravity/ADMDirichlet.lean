module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMUnrestricted
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Ring

/-! # Homogeneous tests with fixed temporal endpoints

Test the canonical equations against a pulse, with an optional
time-dependent spatial translation of the background. The lapse is
one. The velocity of the translation enters the shift. -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Set Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability Variation

theorem differentiate_interval_action {a b : ℝ} (ab : a < b) (f : ℝ → ℝ → ℝ)
    (df : ContDiff ℝ 1 f.uncurry) (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ t, HasDerivAt (fun r => f r t) (g t) 0) :
    HasDerivAt (fun r => ∫ t in a..b, f r t) (∫ t in a..b, g t) 0 := by
  have he := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := f)
    (x₀ := 0) univ_mem (isCompact_Icc (a := a) (b := b))
    measure_Ioc_lt_top.ne Ioc_subset_Icc_self df.contDiffOn
  have e (t) : fderiv ℝ (fun r => f r t) 0 =
      (1 : ℝ →L[ℝ] ℝ).smulRight (g t) := (h t).hasFDerivAt.fderiv
  have hi : IntegrableOn (fun t => fderiv ℝ (fun r => f r t) 0) (Ioc a b) := by
    have c : Continuous (fun t => fderiv ℝ (fun r => f r t) 0) := by
      have es (t) : fderiv ℝ (fun r => f r t) 0 = g t • (1 : ℝ →L[ℝ] ℝ) := by
        rw [e]
        ext
        simp [mul_comm]
      simp_rw [es]
      exact hg.smul continuous_const
    exact c.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp_rw [intervalIntegral.integral_of_le ab.le]
  have hd := he.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi] at hd
  simpa only [e, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    one_smul] using hd

variable {B : Type} [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i)) (F : Flux B d) (s : Set Wave)
    {a b : ℝ} (ab : a < b) (x u : State B) (i : Fin 3)

def trial (f w : ℝ → ℝ) (r t : ℝ) :=
  withL (unitL + w t • Pi.single i.succ 1) (x + (r * f t) • u)

omit [Fintype B] in
theorem trial_fixed {f w : ℝ → ℝ} {t : ℝ} (hf : f t = 0) (hw : w t = 0) (r : ℝ) :
    trial x u i f w r t = withL unitL x := by simp [trial, hf, hw]

theorem trial_theta {f w : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hw : Differentiable ℝ w) (r t : ℝ) :
    theta B (trial x u i f w r t) (deriv (trial x u i f w r) t) =
      (r * deriv f t) * (theta B x u + r * f t * theta B u u) := by
  let z := withL (Pi.single i.succ 1) (0 : State B)
  have he : trial x u i f w r = fun t =>
      withL unitL x + w t • z + (r * f t) • strip u := by
    funext t j
    rcases j with j|j <;> simp [trial, withL, z, strip]
  have hd := ((hasDerivAt_const t (withL unitL x)).add
    ((hw t).hasDerivAt.smul_const z)).add
      (((hf t).hasDerivAt.const_mul r).smul_const (strip u))
  have hz (v : State B) : theta B v z = 0 := by
    change momentum v ⬝ᵥ (0 : Metric) + impulse v ⬝ᵥ (0 : B → ℝ) = 0
    rw [dotProduct_zero, dotProduct_zero, add_zero]
  have e : theta B (trial x u i f w r t) (strip u) = theta B (x + (r * f t) • u) u := rfl
  have de : deriv (trial x u i f w r) t =
      0 + deriv w t • z + (r * deriv f t) • strip u := by rw [he]; exact hd.deriv
  rw [de]
  simp only [map_add, map_smul, hz, e, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_zero, zero_add]

include ab in
theorem trial_derivative {f w : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hw : ContDiff ℝ 1 w)
    (fa : f a = 0) (fb : f b = 0) :
    deriv (fun r => action (density H smooth) F s a b
      (fun t _ => trial x u i f w r t)) 0 =
      volume.real s * (0 - (∫ t in a..b, f t) * euler (H 0) (fun _ => x) 0 u -
        (∫ t in a..b, w t * f t) * euler (H i.succ) (fun _ => x) 0 u) := by
  let J := (density H smooth).jet.comp (constantJet d)
  let A := fun j r t => H j (J (x + (r * f t) • u))
  let K := fun (r t : ℝ) => (r * deriv f t) * (theta B x u + r * f t * theta B u u) -
    (A 0 r t + w t * A i.succ r t)
  have he (r) : action (density H smooth) F s a b (fun t _ => trial x u i f w r t) =
      volume.real s * ∫ t in a..b, K r t := by
    rw [action_constant]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [trial_theta x u i (hf.differentiable (by norm_num)) (hw.differentiable one_ne_zero)]
    unfold trial
    rw [withL_energy, unitL, add_dotProduct, smul_dotProduct, single_one_dotProduct,
      single_one_dotProduct, smul_eq_mul]
    rfl
  have ha (j) : ContDiff ℝ 1 (A j).uncurry := by
    have hc := (smooth j).of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    have h1 := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    exact hc.comp (J.contDiff.comp (show ContDiff ℝ 1
      (fun z : ℝ × ℝ => x + (z.1 * f z.2) • u) by fun_prop))
  have hk : ContDiff ℝ 1 K.uncurry := by
    have h1 := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
    have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
    change ContDiff ℝ 1 (fun z : ℝ × ℝ => (z.1 * deriv f z.2) *
      (theta B x u + z.1 * f z.2 * theta B u u) - ((A 0).uncurry z +
        w z.2 * (A i.succ).uncurry z))
    exact ContDiff.sub (by fun_prop) ((ha 0).add (ContDiff.mul (by fun_prop) (ha _)))
  let E := fun j => euler (H j) (fun _ => x) 0 u
  have da (j t) : HasDerivAt (fun r => A j r t) (f t * E j) 0 := by
    have h : HasDerivAt (fun r : ℝ => x + (r * f t) • u) (f t • u) 0 := by
      simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (f t)).smul_const u).const_add x)
    have e := (((smooth j).differentiable (by norm_num)) (J x)).hasFDerivAt
    have k := e.comp_hasDerivAt_of_eq 0 (J.hasFDerivAt.comp_hasDerivAt 0 h) (by simp)
    rw [map_smul, map_smul, smul_eq_mul] at k
    unfold E
    rw [euler_constant]
    exact k
  let g := fun t => deriv f t * theta B x u - f t * E 0 - (w t * f t) * E i.succ
  have dg (t) : HasDerivAt (fun r => K r t) (g t) 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    have hd := ((h.mul_const (deriv f t)).mul
      (((h.mul_const (f t)).mul_const (theta B u u)).const_add (theta B x u))).sub
      ((da 0 t).add ((da i.succ t).const_mul (w t)))
    convert hd using 1
    unfold g
    simp only [one_mul, zero_mul, add_zero]
    ring
  have f' := hf.continuous_deriv (by norm_num)
  have cg : Continuous g := by
    have cf := hf.continuous
    have cw := hw.continuous
    unfold g
    fun_prop
  have de := (differentiate_interval_action ab K hk g cg dg).const_mul (volume.real s)
  have df : (∫ t in a..b, deriv f t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (hf.differentiable (by norm_num) t).hasDerivAt) (f'.intervalIntegrable a b),
      fa, fb, sub_zero]
  have h1 : IntervalIntegrable (fun t => deriv f t * theta B x u) volume a b :=
    (f'.mul (continuous_const (y := theta B x u))).intervalIntegrable a b
  have h2 : IntervalIntegrable (fun t => f t * E 0) volume a b :=
    (hf.continuous.mul (continuous_const (y := E 0))).intervalIntegrable a b
  have h12 : IntervalIntegrable (fun t => deriv f t * theta B x u - f t * E 0) volume a b :=
    h1.sub h2
  have h3 : IntervalIntegrable (fun t => w t * f t * E i.succ) volume a b :=
    ((hw.continuous.mul hf.continuous).mul (continuous_const (y := E i.succ))).intervalIntegrable a b
  simp_rw [he]
  rw [de.deriv]
  unfold g
  rw [intervalIntegral.integral_sub h12 h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, df, zero_mul]

def pulse (a b t : ℝ) := (t - a) * (b - t)

def speed (a b t : ℝ) := 2 * pulse a b t * (a + b - 2 * t)

theorem displacement (a b t : ℝ) :
    HasDerivAt (fun r => pulse a b r ^ 2) (speed a b t) t := by
  have h := hasDerivAt_id' t
  convert (((h.sub_const a).mul (h.const_sub b)).pow 2) using 1
  · funext r; rfl
  · simp only [speed, pulse, Pi.mul_apply]
    ring

theorem endpoints (a b : ℝ) :
    pulse a b a = 0 ∧ pulse a b b = 0 ∧ speed a b a = 0 ∧ speed a b b = 0 := by
  simp [pulse, speed]

include ab in
theorem speed_integral : 0 < ∫ t in a..b, speed a b t * speed a b t := by
  have c : Continuous (fun t => speed a b t * speed a b t) := by
    unfold speed pulse
    fun_prop
  have pos : 0 < speed a b ((3 * a + b) / 4) := by
    unfold speed pulse
    exact mul_pos (mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))) (by linarith)
  have he := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => 0) ab continuousOn_const c.continuousOn
    (fun t _ => mul_self_nonneg _) ⟨_,⟨by linarith, by linarith⟩,mul_pos pos pos⟩
  simpa using he

variable (q p : B → ℝ)
local notation "D₀" => density H smooth
local notation "x₀" => background q p

include ab in
/-- P6 is tested on canonical variations vanishing at both ends. The
translation test compares histories with the same endpoint data. -/
theorem dirichlet_constraints (hs : volume.real s ≠ 0)
    (stationary : ∀ y, deriv (fun r => action D₀ F s a b
      (fun t _ => trial x₀ y 0 (pulse a b) 0 r t)) 0 = 0)
    (pull : ∀ (k : Fin 3) y, ∀ᶠ r : ℝ in 𝓝 0,
      action D₀ F s a b (fun t _ => trial x₀ y k (speed a b) (speed a b) r t) =
      action D₀ F s a b (fun t _ => trial x₀ y k (speed a b) 0 r t)) :
    (∀ y, fderiv ℝ (homogeneous D₀) x₀ (strip y) = 0) ∧
    (∀ (k : Fin 3) y, let v := translation k (fun _ => x₀) 0
      euler (H k.succ) (fun _ => x₀) 0 y = theta B y v - theta B v y) := by
  obtain ⟨pa,pb,sa,sb⟩ := endpoints a b
  have hf : ContDiff ℝ 2 (pulse a b) := by unfold pulse; fun_prop
  have hw : ContDiff ℝ 2 (speed a b) := by unfold speed pulse; fun_prop
  have pos : 0 < ∫ t in a..b, pulse a b t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hf.continuous.intervalIntegrable a b)
      (fun _ h => mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)) ab
  constructor
  · intro y
    have h := stationary y
    rw [trial_derivative H smooth F s ab x₀ y 0 (w := 0) hf contDiff_const pa pb] at h
    have hz : euler (H 0) (fun _ => x₀) 0 y = 0 := by
      have e := (mul_eq_zero.mp h).resolve_left hs
      simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, sub_zero, zero_sub,
        neg_eq_zero] at e
      exact (mul_eq_zero.mp e).resolve_left pos.ne'
    have eq (r : ℝ) : x₀ + r • strip y = withL unitL (x₀ + r • y) := by
      funext j
      rcases j with j|j
      · simp [background, state, strip, withL, unitL]
      · rfl
    have he : (fun r : ℝ => homogeneous D₀ (x₀ + r • strip y)) =
        fun r : ℝ => H 0 (canonicalJet (constantJet d (x₀ + r • y))) := by
      funext r
      rw [eq, withL_energy, unitL, single_one_dotProduct]
    have dy : HasDerivAt (fun r : ℝ => x₀ + r • strip y) (strip y) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (strip y)).const_add x₀)
    have hd := ((homogeneous_smooth D₀).differentiable (by norm_num) x₀).hasFDerivAt
    rw [← canonical_derivative H smooth, ← he] at hz
    exact (hd.comp_hasDerivAt_of_eq 0 dy (by simp)).deriv.symm.trans hz
  · intro k y
    have hpull : (fun r => action D₀ F s a b
        (fun t _ => trial x₀ y k (speed a b) (speed a b) r t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun r => action D₀ F s a b (fun t _ => trial x₀ y k (speed a b) 0 r t)) := pull k y
    have eq := hpull.deriv_eq
    rw [trial_derivative H smooth F s ab x₀ y k hw (hw.of_le (by norm_num)) sa sb,
      trial_derivative H smooth F s ab x₀ y k (w := 0) hw contDiff_const sa sb] at eq
    have e := mul_left_cancel₀ hs eq
    simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, sub_zero,
      sub_eq_self] at e
    have h := (mul_eq_zero.mp e).resolve_left (speed_integral ab).ne'
    simp [translation, h]

/-- The spatial pullback convention used in this test. The spatial
Jacobian is the identity. Justifying this canonical transformation
for the physical variables is part of the covariance obligation. -/
def translateHistory (k : Fin 3) (z : ℝ → ℝ) (y : ℝ → Wave → State B)
    (t : ℝ) (r : Wave) :=
  let v := y t (r + z t • Pi.single k 1)
  withL (lapseShift v + deriv z t • Pi.single k.succ 1) v

omit [Fintype B] in
theorem translate_trial (a b : ℝ) (r : ℝ) :
    translateHistory i (fun t => pulse a b t ^ 2)
      (fun t _ => trial x u i (speed a b) 0 r t) =
      fun t _ => trial x u i (speed a b) (speed a b) r t := by
  funext t y
  have e (n : Fin 4 → ℝ) (v : State B) : lapseShift (withL n v) = n := rfl
  simp only [translateHistory, trial, (displacement a b t).deriv, e, Pi.zero_apply,
    zero_smul, add_zero]
  rfl

/-- Subextensive action differences suffice because both histories are
homogeneous and scale exactly with the cell volume. -/
theorem equal_on_cell (D : Energy B d) (cell : ℝ → Set Wave)
    (vol : ∀ V > 0, volume.real (cell V) = V) (y z : ℝ → State B)
    (lim : Tendsto (fun V => V⁻¹ * (action D F (cell V) a b (fun t _ => y t) -
      action D F (cell V) a b (fun t _ => z t))) atTop (𝓝 0)) :
    action D F (cell 1) a b (fun t _ => y t) = action D F (cell 1) a b (fun t _ => z t) := by
  let c := action D F (cell 1) a b (fun t _ => y t) - action D F (cell 1) a b (fun t _ => z t)
  have he : Tendsto (fun _ : ℝ => c) atTop (𝓝 0) := by
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hv
    simp only [c, action_constant, vol V hv, vol 1 one_pos, one_mul, ← mul_sub,
      inv_mul_cancel_left₀ hv.ne']
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)

open MeasureTheory.Measure SpatialMomentum

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace G] [ContinuousInv G] [CompactSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G → State B ≃L[ℝ] State B)
    (mul : ∀ g h x, ρ g (ρ h x) = ρ (g * h) x)
    (orbit : ∀ x, Continuous fun g => ρ g x)
    (R : G →* Tensor) (rot : ∀ g, R g ∈ SO)
    (onto : ∀ r ∈ SO, ∃ g, R g = r)
    (geom : ∀ g x, metric (ρ g x) = rotateMetric (R g) (metric x))

variable [MeasurableInv G] [IsInvInvariant μ] [DecidableEq B]

include mul onto in
/-- The translation and background tests use fixed endpoint data.
The separate affine rotation and reversal tests still use variable data. -/
theorem endpoint_reduction
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (bg : ∀ g, ρ g x₀ = x₀)
    (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)
    (inv : ∀ g y v, action D₀ F (cell 1) a b (fun t _ => ρ g (y + t • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (T : State B →ₗ[ℝ] State B) (tx : T x₀ = x₀) (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ g y, T (ρ g y) = ρ g (T y))
    (rev : ∀ y v, action D₀ F (cell 1) a b (fun t _ => T (y + (a + b - t) • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (stationary : ∀ y, deriv (fun r => action D₀ F (cell 1) a b
      (fun t _ => trial x₀ y 0 (pulse a b) 0 r t)) 0 = 0)
    (pull : ∀ (k : Fin 3) y, ∀ᶠ r : ℝ in 𝓝 0,
      let path := fun t (_ : Wave) => trial x₀ y k (speed a b) 0 r t
      Tendsto (fun V => V⁻¹ * (action D₀ F (cell V) a b
        (translateHistory k (fun t => pulse a b t ^ 2) path) -
        action D₀ F (cell V) a b path)) atTop (𝓝 0))
    (p8 : ∀ u v : B → ℝ, u ≠ 0 ∨ v ≠ 0 → ∀ π,
      Fixed (homogeneous D₀) x₀ (gravity B).toContinuousLinearMap (state 0 0 0 u v) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D₀ F (cell V) (fun _ => x₀ + r • state 0 0 0 u v + gravity B (π r)))) 0)
          atTop (𝓝 c))
    (p0 : IsUnit (spinBlock D₀ x₀ spinZero).det) (p2 : IsUnit (spinBlock D₀ x₀ spinTwo).det) :
    BulkDecomposition D₀ x₀ (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) ∧
    Realized (homogeneous D₀) x₀ T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
    Realized (homogeneous D₀) x₀ T (tensorPart μ ρ orbit R rot geom) (cartesian.read.comp spinTwo) := by
  have hs : volume.real (cell 1) ≠ 0 := by rw [vol 1 one_pos]; exact one_ne_zero
  have tests := dirichlet_constraints H smooth F (cell 1) ab q p hs stationary (by
    intro k y
    filter_upwards [pull k y] with r hr
    dsimp only at hr
    simp_rw [translate_trial] at hr
    exact equal_on_cell F D₀ cell vol _ _ hr)
  exact unrestricted_reduction μ ρ mul orbit R rot onto geom H smooth q p F cell vol ab
    bg l inv T tx sq tl tm comm rev tests.1 (Or.inl tests.2) p8 p0 p2

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
