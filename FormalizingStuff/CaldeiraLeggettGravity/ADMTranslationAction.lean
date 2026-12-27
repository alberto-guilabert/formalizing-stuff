module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMTranslationGeometry
public import FormalizingStuff.CaldeiraLeggettGravity.ADMRigidGenerator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.NormNum

/-! # What rigid translations imply for the fixed-endpoint action test

The first variation needs the generator only at the base point.
Controlling finite variations by the same method requires information
at nearby configurations. We separate these two assertions.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

variable {B : Type} [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i)) (F : Flux B d) (x u : State B) (k : Fin 3)
    {a b : ℝ}

local notation "D₀" => density H smooth

/-- At the background the two action derivatives agree in every cell.
No assumption on the finite action difference enters this statement. -/
theorem translated_first_variation (ab : a < b) (gen : RigidGenerator H x) (s : Set Wave) :
    let path := fun r t (_ : Wave) => trial x u k (speed a b) 0 r t
    deriv (fun r => action D₀ F s a b
      (translateHistory k (fun t => pulse a b t ^ 2) (path r))) 0 =
    deriv (fun r => action D₀ F s a b (path r)) 0 := by
  dsimp only
  simp_rw [translate_trial]
  obtain ⟨_,_,sa,sb⟩ := endpoints a b
  have hw : ContDiff ℝ 2 (speed a b) := by unfold speed pulse; fun_prop
  rw [trial_derivative H smooth F s ab x u k hw (hw.of_le (by norm_num)) sa sb,
    trial_derivative H smooth F s ab x u k (w := 0) hw contDiff_const sa sb,
    momentum_of_rigid_generator x H smooth gen]
  simp

include smooth in
/-- Along each canonical ray, the momentum density is constant locally
if the rigid generator law holds throughout a neighbourhood. -/
theorem momentum_locally_constant (gen : ∀ᶠ w in 𝓝 x, RigidGenerator H w) :
    ∀ᶠ r : ℝ in 𝓝 0, H k.succ (canonicalJet (constantJet d (x + r • u))) =
      H k.succ (canonicalJet (constantJet d x)) := by
  let J := (density H smooth).jet.comp (constantJet d)
  let f := fun r : ℝ => H k.succ (J (x + r • u))
  have path : Differentiable ℝ (fun r : ℝ => x + r • u) := by fun_prop
  have df : Differentiable ℝ f :=
    ((smooth k.succ).differentiable (by norm_num)).comp
      (J.differentiable.comp path)
  have lim : Tendsto (fun r : ℝ => x + r • u) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x + r • u) by fun_prop).tendsto 0
  obtain ⟨δ,hδ,sub⟩ := _root_.Metric.mem_nhds_iff.mp (lim.eventually gen)
  have zero : Set.EqOn (deriv f) 0 (_root_.Metric.ball (0 : ℝ) δ) := by
    intro r hr
    have line : HasDerivAt (fun t : ℝ => x + t • u) u r := by
      simpa using (((hasDerivAt_id' r).smul_const u).const_add x)
    have h := (((smooth k.succ).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt r
      (J.hasFDerivAt.comp_hasDerivAt r line)
    have e := momentum_of_rigid_generator (x + r • u) H smooth (sub hr) k u
    rw [euler_constant] at e
    exact h.deriv.trans e
  filter_upwards [_root_.Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr
  have e := _root_.Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) δ).isPreconnected df.differentiableOn zero hr
    (_root_.Metric.mem_ball_self hδ)
  simp only [f, zero_smul, add_zero] at e
  exact e

/-- Finite comparison for the pulse of `endpoint_reduction`. In addition
to the background momentum constraint, this uses the rigid generator law
at nearby constant configurations. The bound on the amplitude is uniform
in time and independent of the regulating cell. -/
theorem translated_action_eq (a b : ℝ)
    (gen : ∀ᶠ w in 𝓝 x, RigidGenerator H w)
    (base : H k.succ (canonicalJet (constantJet d x)) = 0) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ s : Set Wave,
      let path := fun t (_ : Wave) => trial x u k (speed a b) 0 r t
      action D₀ F s a b (translateHistory k (fun t => pulse a b t ^ 2) path) =
        action D₀ F s a b path := by
  obtain ⟨δ,hδ,sub⟩ := _root_.Metric.mem_nhds_iff.mp
    (momentum_locally_constant H smooth x u k gen)
  have hw : ContDiff ℝ 2 (speed a b) := by unfold speed pulse; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    hw.continuous.continuousOn
  have small : ∀ᶠ r : ℝ in 𝓝 0, ‖r‖ * C < δ :=
    (continuousAt_id.norm.mul_const C).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [small] with r hr
  intro s
  dsimp only
  rw [translate_trial, action_constant, action_constant]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have hrt : r * speed a b t ∈ _root_.Metric.ball (0 : ℝ) δ := by
    rw [_root_.Metric.mem_ball, dist_zero_right, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg r)) hr
  have hz : H k.succ (canonicalJet (constantJet d (x + (r * speed a b t) • u))) = 0 :=
    (sub hrt).trans base
  have diff := hw.differentiable (by norm_num)
  dsimp only
  rw [trial_theta x u k diff diff, trial_theta x u k (w := 0) diff (differentiable_const (0 : ℝ))]
  simp only [trial, withL_energy, add_dotProduct, smul_dotProduct, single_one_dotProduct,
    hz, smul_zero, add_zero]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
