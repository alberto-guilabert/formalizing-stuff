module

public import FormalizingStuff.CaldeiraLeggettGravity.Cell
public import FormalizingStuff.CaldeiraLeggettGravity.HomogeneousReduction
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Restriction of the regulated bulk action to homogeneous histories

For spatially constant jets only the volume of each cell enters.
Use the actual Hamiltonian integrated over that cell for the velocity
test and the second variation in (26). For (35) the velocity is the
time derivative of the transformed history, including the reversal of
the interval. Smooth histories may have different endpoint data.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

/-- Only the volume clause of M8 is needed on homogeneous fields. -/
structure CellFamily (Ω : Type) [MeasurableSpace Ω] where
  measure : Measure Ω
  region : ℝ → Set Ω
  size : ∀ V > 0, measure.real (region V) = V

namespace CellFamily
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : CellFamily Ω) {H : E → ℝ} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {T : E →ₗ[ℝ] E} {σ a b V : ℝ}

def energy (H : E → ℝ) (V : ℝ) (x : E) : ℝ :=
  ∫ _ in C.region V, H x ∂C.measure

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem energy_eq (H : E → ℝ) (hV : 0 < V) :
    C.energy H V = fun x => V * H x := by
  funext x
  rw [energy, setIntegral_const, C.size V hV, smul_eq_mul]

theorem first (smooth : Differentiable ℝ H) (hV : 0 < V) (x v : E) :
    fderiv ℝ (C.energy H V) x v = V * fderiv ℝ H x v := by
  rw [C.energy_eq H hV, fderiv_const_mul (smooth x) V]
  rfl

/-- The static homogeneous derivative follows from the vanishing
large-cell first variation for the constant tests. -/
theorem stationary (smooth : Differentiable ℝ H) {x : E}
    (rest : ∀ u, Tendsto (fun V => fderiv ℝ (C.energy H V) x u) atTop (𝓝 0)) :
    ∀ u, fderiv ℝ H x u = 0 := by
  intro u
  apply Cell.extensive_zero
  apply (rest u).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  exact C.first smooth hV x u

/-- Test the same momentum path in every cell, before any normalization
of the energy or differentiation with respect to the variation. -/
def Stable {U : Type} [Fintype U] (H : E → ℝ) (x : E) (A : (U → ℝ) →ₗ[ℝ] E)
    (env : Submodule ℝ E) : Prop :=
  ∀ z ∈ env, z ≠ 0 → ∀ π,
    (∀ V > 0, Fixed (C.energy H V) x A.toContinuousLinearMap z π) →
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun V : ℝ =>
      V⁻¹ * deriv (deriv (fun r : ℝ => C.energy H V (x + r • z + A (π r)))) 0)
      atTop (𝓝 L)

theorem stability {U : Type} [Fintype U] {x : E} {A : (U → ℝ) →ₗ[ℝ] E}
    {env : Submodule ℝ E} (smooth : Differentiable ℝ H) (stable : C.Stable H x A env) :
    HomogeneousStability H x A env := by
  intro z hz hn π fix
  have fixed (V : ℝ) (hV : 0 < V) : Fixed (C.energy H V) x A.toContinuousLinearMap z π := by
    refine ⟨fix.1, fix.2.1, ?_⟩
    filter_upwards [fix.2.2] with r hr
    intro u
    rw [C.first smooth hV, hr u, mul_zero]
  obtain ⟨L,hL,ht⟩ := stable z hz hn π fixed
  refine ⟨L,hL,ht.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  rw [C.energy_eq H hV]

/-- The bulk term on a homogeneous history, with both spatial and time
integrals retained. -/
def action (H : E → ℝ) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (a b V : ℝ) (γ : ℝ → E) : ℝ :=
  ∫ t in a..b, (∫ _ in C.region V, θ (γ t) (deriv γ t) - H (γ t) ∂C.measure)

/-- The background equation tested against homogeneous variations
with fixed temporal endpoints. The derivative is taken in each cell
before taking the large-volume limit. -/
def DirichletStationary (H : E → ℝ) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x : E) (a b : ℝ) : Prop :=
  ∀ η : ℝ → E, (∀ n : ℕ, ContDiff ℝ n η) → η a = 0 → η b = 0 →
    Tendsto (fun V : ℝ => V⁻¹ * deriv (fun s : ℝ =>
      C.action H θ a b V (fun t => x + s • η t)) 0) atTop (𝓝 0)

private theorem differentiate_interval (F dF : ℝ → ℝ → ℝ)
    (hc : ∀ s, Continuous (F s)) (hd : Continuous (Function.uncurry dF))
    (diff : ∀ s t, HasDerivAt (fun r => F r t) (dF s t) s) (a b : ℝ) :
    HasDerivAt (fun s => ∫ t in a..b, F s t) (∫ t in a..b, dF 0 t) 0 := by
  have hs : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hk : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.uIcc a b) :=
    isCompact_Icc.prod isCompact_uIcc
  obtain ⟨K,hK⟩ := hk.bddAbove_image hd.norm.continuousOn
  have hd0 : Continuous (dF 0) :=
    hd.comp (show Continuous (fun t : ℝ => ((0 : ℝ),t)) by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := dF) (bound := fun _ => K) hs
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc 0).intervalIntegrable a b) hd0.aestronglyMeasurable ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ s _ => diff s t)).2
  exact Eventually.of_forall fun t ht s h =>
    hK ⟨(s,t), ⟨h,Set.uIoc_subset_uIcc ht⟩, rfl⟩

/-- First variation of the actual cell action in the direction w(t)u.
The kinetic contribution is an endpoint term, retained here even
when the endpoints differ. -/
theorem action_first (smooth : ContDiff ℝ 2 H) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (x u : E) {w d : ℝ → ℝ} (dw : ∀ t, HasDerivAt w (d t) t) (cd : Continuous d)
    (a b : ℝ) (hV : 0 < V) :
    HasDerivAt (fun s : ℝ => C.action H θ a b V (fun t => x + s • (w t • u)))
      (V * ((w b - w a) * θ x u - (∫ t in a..b, w t) * fderiv ℝ H x u)) 0 := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun t => (dw t).continuousAt
  let F (s t : ℝ) := s * (d t * (θ x u + s * (w t * θ u u))) - H (x + s • (w t • u))
  let dF (s t : ℝ) := d t * (θ x u + 2 * s * (w t * θ u u)) -
    fderiv ℝ H (x + s • (w t • u)) (w t • u)
  have hc (s : ℝ) : Continuous (F s) := by
    have := smooth.continuous
    unfold F
    fun_prop
  have hd : Continuous (Function.uncurry dF) := by
    simp only [dF]
    apply Continuous.sub
    · fun_prop
    · exact (smooth.continuous_fderiv_apply (by norm_num)).comp
        (show Continuous (fun z : ℝ × ℝ => (x + z.1 • (w z.2 • u), w z.2 • u)) by fun_prop)
  have diff (s t : ℝ) : HasDerivAt (fun r => F r t) (dF s t) s := by
    have line : HasDerivAt (fun r : ℝ => x + r • (w t • u)) (w t • u) s := by
      simpa using ((hasDerivAt_id' s).smul_const (w t • u)).const_add x
    unfold F dF
    refine HasDerivAt.fun_sub ?_
      (((smooth.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s line)
    convert (hasDerivAt_id' s).fun_mul
      ((((hasDerivAt_id' s).mul_const (w t * θ u u)).const_add (θ x u)).const_mul (d t)) using 1
    ring
  have dv (s t : ℝ) : deriv (fun r => x + s • (w r • u)) t = s • (d t • u) :=
    ((((dw t).smul_const u).const_smul s).const_add x).deriv
  have kinetic (s t : ℝ) : θ (x + s • (w t • u)) (s • (d t • u)) =
      s * (d t * (θ x u + s * (w t * θ u u))) := by
    rw [map_smul, map_smul]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have val : (∫ t in a..b, dF 0 t) =
      (w b - w a) * θ x u - (∫ t in a..b, w t) * fderiv ℝ H x u := by
    simp only [dF, mul_zero, zero_mul, add_zero, zero_smul, map_smul, smul_eq_mul]
    rw [intervalIntegral.integral_sub ((cd.intervalIntegrable a b).mul_const _)
      ((cw.intervalIntegrable a b).mul_const _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dw t) (cd.intervalIntegrable a b)]
  rw [← val]
  unfold action
  simp only [dv, kinetic, setIntegral_const, C.size V hV, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  exact (differentiate_interval F dF hc hd diff a b).const_mul V

/-- A single positive Dirichlet weight detects the derivative in
every constant spatial direction. No test changes either endpoint. -/
theorem stationary_of_action (smooth : ContDiff ℝ 2 H) {x : E} (ab : a < b)
    (rest : C.DirichletStationary H θ x a b) : ∀ u, fderiv ℝ H x u = 0 := by
  intro u
  let w := fun t : ℝ => (t - a) * (b - t)
  let d := fun t : ℝ => (b - t) - (t - a)
  have dw (t : ℝ) : HasDerivAt w (d t) t := by
    simpa [w, d, sub_eq_add_neg] using
      ((hasDerivAt_id' t).sub_const a).fun_mul ((hasDerivAt_id' t).const_sub b)
  have cw : Continuous w := by unfold w; fun_prop
  have cd : Continuous d := by unfold d; fun_prop
  have pos : 0 < ∫ t in a..b, w t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (cw.intervalIntegrable a b)
      (fun t ht => mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) ab
  have test := rest (fun t => w t • u) (fun n => by unfold w; fun_prop)
    (by simp [w]) (by simp [w])
  have zero : -((∫ t in a..b, w t) * fderiv ℝ H x u) = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds test
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    rw [(C.action_first smooth θ x u dw cd a b hV).deriv, inv_mul_cancel_left₀ hV.ne']
    simp [w]
  exact (mul_eq_zero.mp (neg_eq_zero.mp zero)).resolve_left pos.ne'

def timeArg (σ a b t : ℝ) : ℝ := if σ = 1 then t else a + b - t

/-- The normalized bulk difference vanishes in the limit. This allows
subextensive boundary differences. The tests range over smooth
histories with both endpoints free to vary between tests. -/
def Invariant (H : E → ℝ) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E) (σ a b : ℝ) : Prop :=
  ∀ γ : ℝ → E, (∀ n : ℕ, ContDiff ℝ n γ) →
    Tendsto (fun V : ℝ => V⁻¹ * (C.action H θ a b V (fun t => T (γ (timeArg σ a b t))) -
      C.action H θ a b V γ)) atTop (𝓝 0)

/-- A boundary defect with uniformly bounded density is negligible per
unit volume under the area bound in M8. The measure can already include
the compact time interval. The bound K may depend on the history. -/
theorem invariant_of_flux {Y : Type} [MeasurableSpace Y]
    (surface : ℝ → Measure Y) [∀ V, IsFiniteMeasure (surface V)] (A : ℝ)
    (area : ∀ V > 0, (surface V).real Set.univ ≤ A * V ^ (2 / 3 : ℝ))
    (defect : ∀ γ : ℝ → E, (∀ n : ℕ, ContDiff ℝ n γ) →
      ∃ (K : ℝ) (f : ℝ → Y → ℝ), 0 ≤ K ∧ ∀ V > 0,
        (∀ᵐ y ∂surface V, ‖f V y‖ ≤ K) ∧
        C.action H θ a b V (fun t => T (γ (timeArg σ a b t))) - C.action H θ a b V γ =
          ∫ y, f V y ∂surface V) :
    C.Invariant H θ T σ a b := by
  intro γ hγ
  obtain ⟨K,f,hK,he⟩ := defect γ hγ
  have ht : Tendsto (fun V : ℝ => K * A * V ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (K * A)
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  obtain ⟨bound,eq⟩ := he V hV
  rw [eq, norm_mul, norm_inv, Real.norm_of_nonneg hV.le]
  calc
    _ ≤ V⁻¹ * (K * (surface V).real Set.univ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const bound) (inv_nonneg.mpr hV.le)
    _ ≤ V⁻¹ * (K * (A * V ^ (2 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (area V hV) hK) (inv_nonneg.mpr hV.le)
    _ = _ := by
      rw [show -(1 / 3 : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one hV.ne']
      ring

private theorem time_integral (sign : σ = 1 ∨ σ = -1) (a b : ℝ) (f : ℝ → ℝ) :
    (∫ t in a..b, f (timeArg σ a b t)) = ∫ t in a..b, f t := by
  rcases sign with rfl | rfl
  · simp [timeArg]
  · have ne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [timeArg, ite_eq_right ne]
    rw [intervalIntegral.integral_comp_sub_left f, add_sub_cancel_right, add_sub_cancel_left]

private theorem time_slope (sign : σ = 1 ∨ σ = -1) (a b r : ℝ) :
    HasDerivAt (timeArg σ a b) σ r := by
  change HasDerivAt (fun t => timeArg σ a b t) σ r
  rcases sign with rfl | rfl
  · simpa [timeArg] using hasDerivAt_id' r
  · have ne : (-1 : ℝ) ≠ 1 := by norm_num
    simpa [timeArg, ne] using (hasDerivAt_id' r).const_sub (a + b)

theorem transformed_action (H : E → ℝ) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (T : E →ₗ[ℝ] E)
    (sign : σ = 1 ∨ σ = -1) (a b : ℝ) (hV : 0 < V) (x v : E) :
    C.action H θ a b V (fun t => T (x + timeArg σ a b t • v)) =
      V * (∫ t in a..b, σ * θ (T (x + t • v)) (T v) - H (T (x + t • v))) := by
  have d (r : ℝ) : deriv (fun t => T (x + timeArg σ a b t • v)) r = σ • T v := by
    simp only [map_add, map_smul]
    exact (((time_slope sign a b r).smul_const (T v)).const_add (T x)).deriv
  unfold action
  simp only [d, setIntegral_const, C.size V hV, map_smul, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  exact congrArg (fun y : ℝ => V * y) (time_integral sign a b
    (fun t => σ * θ (T (x + t • v)) (T v) - H (T (x + t • v))))

/-- Recover exactly the hypothesis used by `AffineSymmetry.signed`.
The reversed derivative contributes σ, while the interval substitution
introduces no additional sign. -/
theorem affine (sign : σ = 1 ∨ σ = -1) (inv : C.Invariant H θ T σ a b) :
    AffineSymmetry H θ T σ a b := by
  intro x v
  have ht := inv (fun t => x + t • v) (fun _ =>
    contDiff_const.add (contDiff_id.smul contDiff_const))
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  have base : C.action H θ a b V (fun t => x + t • v) =
      V * (∫ t in a..b, θ (x + t • v) v - H (x + t • v)) := by
    simpa [timeArg] using C.transformed_action H θ LinearMap.id
      (σ := 1) (Or.inl rfl) a b hV x v
  rw [C.transformed_action H θ T sign a b hV x v, base, ← mul_sub,
    inv_mul_cancel_left₀ hV.ne']

end CellFamily
end FormalizingStuff.CaldeiraLeggettGravity
