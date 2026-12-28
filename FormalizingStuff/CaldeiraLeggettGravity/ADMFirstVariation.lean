module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMFieldEquations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # First variation on an arbitrary smooth homogeneous history

Subtract the total derivative of θ(y,Y) before differentiating in the
parameter. This isolates the endpoint term for nonlinear families and
avoids any interchange of mixed derivatives.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

variable {B : Type} [Fintype B] {d : ℕ}

def kineticPair (B : Type) [Fintype B] : State B →L[ℝ] State B →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (theta B)).toContinuousLinearMap

def canonicalPart (B : Type) [Fintype B] : State B →L[ℝ] State B :=
  LinearMap.toContinuousLinearMap {
    toFun := strip
    map_add' := by intro x y; funext i; rcases i with i|i <;> simp [strip]
    map_smul' := by intro a y; funext i; rcases i with i|i <;> simp [strip] }

variable (D : Energy B d) {a b : ℝ} (y : ℝ → State B)

/-- Residual of Hamilton's equation paired with a test direction. -/
def residual (t : ℝ) (u : State B) : ℝ :=
  kineticPair B u (deriv y t) - kineticPair B (deriv y t) u -
    fderiv ℝ (homogeneous D) (y t) u

theorem residual_continuous (hy : ContDiff ℝ ∞ y)
    {u : ℝ → State B} (hu : Continuous u) : Continuous (fun t => residual D y t (u t)) := by
  have cy := hy.continuous_deriv (by simp)
  have ch := ((homogeneous_smooth D).continuous_fderiv (by norm_num)).comp hy.continuous
  exact (((kineticPair B).continuous.comp hu |>.clm_apply cy).sub
    ((kineticPair B).continuous.comp cy |>.clm_apply hu)).sub (ch.clm_apply hu)

private theorem time_rate {Y : ℝ → ℝ → State B} (hY : ContDiff ℝ ∞ Y.uncurry) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => deriv (Y p.1) p.2) := by
  have eq (p : ℝ × ℝ) : deriv (Y p.1) p.2 = fderiv ℝ Y.uncurry p (0,1) := by
    have dt := HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2)
    exact (((hY.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.2 dt).deriv
  simp_rw [eq]
  exact (hY.fderiv_right (by simp : (1 : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiff_const

theorem first_variation (ab : a < b) (hy : ContDiff ℝ ∞ y)
    (Y : ℝ → ℝ → State B) (hY : ContDiff ℝ ∞ Y.uncurry) (base : Y 0 = y)
    (ends : ∀ r, Y r a = y a ∧ Y r b = y b) (u : ℝ → State B) (cu : Continuous u)
    (du : ∀ t, HasDerivAt (fun r => Y r t) (u t) 0) :
    HasDerivAt (fun r => ∫ t in a..b,
        theta B (Y r t) (deriv (Y r) t) - homogeneous D (Y r t))
      (∫ t in a..b, residual D y t (u t)) 0 := by
  let θ := kineticPair B
  let K := fun r t => θ (Y r t - y t) (deriv (Y r) t) -
    θ (deriv y t) (Y r t) - homogeneous D (Y r t)
  have rate := time_rate hY
  have dy : ContDiff ℝ 1 (deriv y) := (hy.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).deriv'
  have sy : ContDiff ℝ 1 y := hy.of_le (by simp)
  have family : ContDiff ℝ 1 Y.uncurry := hY.of_le (by simp)
  have ck : ContDiff ℝ 1 K.uncurry :=
    (((θ.contDiff.comp (family.sub (sy.comp contDiff_snd))).clm_apply rate).sub
      ((θ.contDiff.comp (dy.comp contDiff_snd)).clm_apply family)).sub
        (((homogeneous_smooth D).of_le (by norm_num)).comp family)
  have dk (t) : HasDerivAt (fun r => K r t) (residual D y t (u t)) 0 := by
    have dv : DifferentiableAt ℝ (fun r => deriv (Y r) t) 0 :=
      ((rate.comp (contDiff_id.prodMk (contDiff_const (c := t)))).differentiable one_ne_zero 0)
    have h := (((θ.hasFDerivAt.comp_hasDerivAt 0 ((du t).sub_const (y t))).clm_apply
      dv.hasDerivAt).sub ((θ (deriv y t)).hasFDerivAt.comp_hasDerivAt 0 (du t))).sub
        ((((homogeneous_smooth D).differentiable (by norm_num)) (Y 0 t)).hasFDerivAt.comp_hasDerivAt
          0 (du t))
    simpa only [Function.comp_def, base, sub_self, map_zero, _root_.zero_apply,
      add_zero] using! h
  have split (r) : (∫ t in a..b, theta B (Y r t) (deriv (Y r) t) - homogeneous D (Y r t)) =
      (∫ t in a..b, K r t) + (θ (y b) (y b) - θ (y a) (y a)) := by
    have cr : ContDiff ℝ ∞ (Y r) := hY.comp ((contDiff_const (c := r)).prodMk contDiff_id)
    let f := fun t => θ (deriv y t) (Y r t) + θ (y t) (deriv (Y r) t)
    have df (t) : HasDerivAt (fun s => θ (y s) (Y r s)) (f t) t :=
      (θ.hasFDerivAt.comp_hasDerivAt t (hy.differentiable (by simp) t).hasDerivAt).clm_apply
        (cr.differentiable (by simp) t).hasDerivAt
    have cf : Continuous f := ((θ.continuous.comp dy.continuous).clm_apply cr.continuous).add
      ((θ.continuous.comp hy.continuous).clm_apply (cr.continuous_deriv (by simp)))
    have ik := ck.continuous.comp (show Continuous (fun t : ℝ => (r,t)) by fun_prop)
    change Continuous (K r) at ik
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => df t)
      (cf.intervalIntegrable a b)
    rw [(ends r).1, (ends r).2] at ft
    rw [← ft, ← intervalIntegral.integral_add (ik.intervalIntegrable a b)
      (cf.intervalIntegrable a b)]
    apply intervalIntegral.integral_congr
    intro t _
    change θ (Y r t) (deriv (Y r) t) - homogeneous D (Y r t) = K r t + f t
    simp only [K, f, map_sub, _root_.sub_apply]
    ring
  simp_rw [split]
  exact (differentiate_interval_action ab K ck _ (residual_continuous D y hy cu) dk).add_const _

/-- Stationarity for smooth families with fixed endpoints. -/
def Stationary (a b : ℝ) : Prop :=
  ∀ Y : ℝ → ℝ → State B, ContDiff ℝ ∞ Y.uncurry → Y 0 = y →
    (∀ r, Y r a = y a ∧ Y r b = y b) →
    HasDerivAt (fun r => ∫ t in a..b,
      theta B (Y r t) (deriv (Y r) t) - homogeneous D (Y r t)) 0 0

variable (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i))
local notation "D₀" => density H smooth

theorem stationary_of_field (ab : a < b) (hy : ContDiff ℝ ∞ y)
    (eq : FieldEquations H smooth a b (fun t _ => y t)) : Stationary D₀ y a b := by
  intro Y hY base ends
  let u := fun t => fderiv ℝ Y.uncurry (0,t) (1,0)
  have cu : Continuous u := ((hY.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have du (t) : HasDerivAt (fun r => Y r t) (u t) 0 :=
    (hY.differentiable (by simp) (0,t)).hasFDerivAt.comp_hasDerivAt 0
      (HasDerivAt.prodMk (hasDerivAt_id' 0) (hasDerivAt_const (0 : ℝ) t))
  have h := first_variation D₀ y ab hy Y hY base ends u cu du
  have van (t) (ht : t ∈ Ioo a b) : residual D₀ y t (u t) = 0 := by
    obtain ⟨v,hv,law⟩ := eq t ht 0
    have e := hv.unique ((canonicalPart B).hasFDerivAt.comp_hasDerivAt t
      (hy.differentiable (by simp) t).hasDerivAt)
    have w := law (u t)
    rw [bulkEuler_constant, e] at w
    exact sub_eq_zero.mpr w.symm
  have z : (∫ t in a..b, residual D₀ y t (u t)) = 0 := by
    rw [intervalIntegral.integral_of_le ab.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero van
  rwa [z] at h

/-- Interior test functions recover every pointwise equation, including
the lapse and shift constraints, by the fundamental lemma of variations. -/
theorem field_of_stationary (ab : a < b) (hy : ContDiff ℝ ∞ y)
    (stat : Stationary D₀ y a b) : FieldEquations H smooth a b (fun t _ => y t) := by
  intro t ht r
  refine ⟨canonicalPart B (deriv y t), (canonicalPart B).hasFDerivAt.comp_hasDerivAt t
    (hy.differentiable (by simp) t).hasDerivAt, ?_⟩
  intro u
  rw [bulkEuler_constant]
  let f := fun s => residual D₀ y s u
  have cf : Continuous f := residual_continuous D₀ y hy continuous_const
  have ae : f =ᵐ[volume.restrict (Ioo a b)] (fun _ => 0) := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (cf.locallyIntegrable.locallyIntegrableOn _)
    intro g dg _ support
    have vanish (s) (hs : s ∉ Ioo a b) : g s = 0 := by
      by_contra hn
      exact hs (support (subset_closure (show s ∈ Function.support g from hn)))
    let Y := fun (e s : ℝ) => y s + e • (g s • u)
    have hY : ContDiff ℝ ∞ Y.uncurry := (hy.comp contDiff_snd).add
      (contDiff_fst.smul ((dg.comp contDiff_snd).smul contDiff_const))
    have base : Y 0 = y := by funext s; simp [Y]
    have ends (e) : Y e a = y a ∧ Y e b = y b := by
      simp [Y, vanish a (by simp), vanish b (by simp)]
    have de (s) : HasDerivAt (fun e => Y e s) (g s • u) 0 := by
      simpa [Y] using (((hasDerivAt_id' (0 : ℝ)).smul_const (g s • u)).const_add (y s))
    have h := (first_variation D₀ y ab hy Y hY base ends _
      (dg.continuous.smul continuous_const) de).unique (stat Y hY base ends)
    have test (s) : residual D₀ y s (g s • u) = g s • f s := by
      simp only [f, residual, map_smul, _root_.smul_apply, smul_sub]
    change (∫ s in a..b, residual D₀ y s (g s • u)) = 0 at h
    simp_rw [test] at h
    rw [intervalIntegral.integral_of_le ab.le, integral_Ioc_eq_integral_Ioo] at h
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by
      rw [vanish s hs, zero_smul])] at h
  have zero : f t = 0 := eqOn_Ioo_of_ae_eq volume ae cf.continuousOn continuousOn_const ht
  exact (sub_eq_zero.mp zero).symm

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
