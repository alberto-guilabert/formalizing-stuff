module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMSpatial
public import FormalizingStuff.CaldeiraLeggettGravity.ADMConstraints
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.NormNum

/-! # First variation of a spatially integrated constraint at a constant field

Subtract the background density inside the integral. The resulting
functional is finite on Schwartz directions even if the unperturbed
density is nonzero. Its derivative sees only the zero-order jet of
the spatial integral of the perturbation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

private theorem axis_affine (i : Fin 3) (n : ℕ) (c r : ℝ) (f : 𝓢(Wave, ℝ)) :
    (partialAt i)^[n] (fun y => c + r * f y) =
      fun y => (if n = 0 then c else 0) + r * ((axisDeriv i)^[n] f) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    let g := (axisDeriv i)^[n] f
    funext y
    have e := (((g.hasFDerivAt y).const_mul r).const_add (if n = 0 then c else 0)).fderiv
    rw [partialAt, e, ite_eq_right (Nat.succ_ne_zero _), zero_add]
    rfl

variable {B : Type} {d : ℕ}

/-- A localized canonical variation, with both lapse and shift held fixed. -/
def testField (f : Canon B → 𝓢(Wave, ℝ)) (y : Wave) : State B :=
  Sum.elim 0 (fun i => f i y)

def testJet (d : ℕ) (f : Canon B → 𝓢(Wave, ℝ)) (y : Wave) : CanonJets B d :=
  fun i => spatialJet i.2 (f i.1) y

variable [Fintype B]

theorem canonicalJet_affine (x : State B) (f : Canon B → 𝓢(Wave, ℝ)) (r : ℝ) (y : Wave) :
    canonicalJet (jets d (fun w => x + r • testField f w) y) =
      canonicalJet (constantJet d x) + r • testJet d f y := by
  funext ⟨i,a⟩
  change spatial a (fun w => x (.inr i) + r * f i w) y =
    (if a = 0 then x (.inr i) else 0) + r * spatialJet a (f i) y
  have hc := congrFun (spatial_constant a (x (.inr i))) y
  rw [← hc]
  simp only [spatial, axis_affine, iter_constant, spatialJet]

/-- Background-subtracted charge of one constraint density. -/
def relativeCharge (K : CanonJets B d → ℝ) (x : State B) (f : Canon B → 𝓢(Wave, ℝ)) (r : ℝ) :=
  ∫ y, K (canonicalJet (jets d (fun w => x + r • testField f w) y)) -
    K (canonicalJet (constantJet d x))

variable (K : CanonJets B d → ℝ) (smooth : ContDiff ℝ 2 K)
    (x : State B) (f : Canon B → 𝓢(Wave, ℝ))

theorem testJet_integrable (d : ℕ) : Integrable (testJet d f) :=
  Integrable.of_eval fun i => (spatialJet i.2 (f i.1)).integrable

theorem integral_testJet (d : ℕ) :
    (∫ y, testJet d f y) = canonicalJet (constantJet d (fun i => ∫ y, testField f y i)) := by
  funext ⟨i,a⟩
  rw [eval_integral (testJet_integrable f d).eval]
  exact integral_spatialJet a (f i)

private theorem testJet_bound (d : ℕ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, ‖testJet d f y‖ ≤ R := by
  let c : Canon B × Order d → ℝ := fun i => SchwartzMap.seminorm ℝ 0 0 (spatialJet i.2 (f i.1))
  refine ⟨‖c‖,norm_nonneg _,fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  intro i
  exact (SchwartzMap.norm_le_seminorm ℝ (spatialJet i.2 (f i.1)) y).trans
    ((le_abs_self (c i)).trans (norm_le_pi_norm c i))

omit [Fintype B] in
private theorem testJet_continuous (d : ℕ) : Continuous (testJet d f) :=
  continuous_pi fun i => (spatialJet i.2 (f i.1)).continuous

include smooth in
theorem relativeCharge_integrable (r : ℝ) :
    Integrable (fun y => K (canonicalJet (jets d (fun w => x + r • testField f w) y)) -
      K (canonicalJet (constantJet d x))) := by
  let j := canonicalJet (constantJet d x)
  obtain ⟨R,hR,bound⟩ := testJet_bound f d
  let s := _root_.Metric.closedBall j (‖r‖ * R)
  obtain ⟨C,hC⟩ := (isCompact_closedBall j (‖r‖ * R)).exists_bound_of_continuousOn
    (smooth.continuous_fderiv (by norm_num)).continuousOn
  simp_rw [canonicalJet_affine]
  have cont : Continuous (fun y => K (j + r • testJet d f y) - K j) :=
    (smooth.continuous.comp ((continuous_const (y := j)).add
      ((continuous_const (y := r)).smul (testJet_continuous f d)))).sub (continuous_const (y := K j))
  apply (((testJet_integrable f d).norm.const_mul ‖r‖).const_mul C).mono' cont.aestronglyMeasurable
  filter_upwards with y
  have hy : j + r • testJet d f y ∈ s := by
    unfold s
    rw [_root_.Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul]
    exact mul_le_mul_of_nonneg_left (bound y) (norm_nonneg _)
  have he := (convex_closedBall j (‖r‖ * R)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => smooth.differentiable (by norm_num) z) hC
    (_root_.Metric.mem_closedBall_self (mul_nonneg (norm_nonneg r) hR)) hy
  rw [add_sub_cancel_left, norm_smul] at he
  exact he

include smooth in
/-- The derivative of the actual integral. Positive spatial orders drop
out by integration by parts on Schwartz fields, without a cell limit. -/
theorem relativeCharge_derivative :
    HasDerivAt (relativeCharge K x f)
      (euler K (fun _ => x) 0 (fun i => ∫ y, testField f y i)) 0 := by
  let j := canonicalJet (constantJet d x)
  let A (r : ℝ) (y : Wave) := K (j + r • testJet d f y) - K j
  let L (r : ℝ) (y : Wave) := fderiv ℝ K (j + r • testJet d f y) (testJet d f y)
  have eq : relativeCharge K x f = fun r => ∫ y, A r y := by
    funext r
    simp only [relativeCharge, canonicalJet_affine, A, j]
  have diff (y : Wave) (r : ℝ) : HasDerivAt (fun s => A s y) (L r y) r := by
    have line : HasDerivAt (fun s : ℝ => j + s • testJet d f y) (testJet d f y) r := by
      simpa using (((hasDerivAt_id' r).smul_const (testJet d f y)).const_add j)
    exact (((smooth.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt r line).sub_const (K j)
  obtain ⟨R,_,bound⟩ := testJet_bound f d
  obtain ⟨C,hC⟩ := (isCompact_closedBall j R).exists_bound_of_continuousOn
    (smooth.continuous_fderiv (by norm_num)).continuousOn
  have major (y : Wave) (r : ℝ) (hr : r ∈ _root_.Metric.ball (0 : ℝ) 1) :
      ‖L r y‖ ≤ C * ‖testJet d f y‖ := by
    have h : j + r • testJet d f y ∈ _root_.Metric.closedBall j R := by
      rw [_root_.Metric.mem_ball, dist_zero_right] at hr
      rw [_root_.Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.le).trans (bound y)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC _ h) (norm_nonneg _))
  have int : Integrable (A 0) := by simp [A]
  have meas (r : ℝ) : Continuous (A r) :=
    (smooth.continuous.comp ((continuous_const (y := j)).add
      ((continuous_const (y := r)).smul (testJet_continuous f d)))).sub (continuous_const (y := K j))
  have l0 : L 0 = fun y => fderiv ℝ K j (testJet d f y) := by simp [L]
  have lm : Continuous (L 0) := by
    rw [l0]
    exact (fderiv ℝ K j).continuous.comp (testJet_continuous f d)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (_root_.Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun r => (meas r).aestronglyMeasurable) int
    lm.aestronglyMeasurable (ae_of_all _ major) ((testJet_integrable f d).norm.const_mul C)
    (ae_of_all _ fun y r _ => diff y r)).2
  rw [l0, ContinuousLinearMap.integral_comp_comm _ (testJet_integrable f d),
    integral_testJet] at h
  rw [eq, euler_constant]
  exact h

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
