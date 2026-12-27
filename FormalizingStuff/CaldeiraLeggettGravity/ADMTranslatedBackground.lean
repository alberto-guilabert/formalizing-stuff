module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMTranslationGeometry
public import FormalizingStuff.CaldeiraLeggettGravity.ADMConstantChart
import Mathlib.Tactic.Linarith

/-! # The translation test on solutions of the homogeneous canonical equations

Only the orbit of the background is used. Covariance on that orbit
and the lift to the remaining canonical fields are explicit physical
inputs. No comparison of the actions of two off-shell histories is used.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability SpatialMomentum

variable {B : Type} {d : ℕ} (q p : B → ℝ) {a b : ℝ}

local notation "x₀" => background q p

/-- The endpoint-fixing translation is the identity to first order at
both ends. In particular it fixes the full initial and final data. -/
theorem pulse_fixes_data (k : Fin 3) (y : ℝ → Wave → State B)
    {t : ℝ} (ht : t = a ∨ t = b) :
    translateHistory k (fun s => pulse a b s ^ 2) y t = y t := by
  apply translateHistory_fixed
  · rcases ht with rfl|rfl <;> simp [pulse]
  · rw [(displacement a b t).deriv]
    rcases ht with rfl|rfl <;> simp [speed, pulse]

/-- Variables not determined by the metric pullback are listed separately.
For slice data pulled back as spatial tensors or densities, the spatial
Jacobian is the identity and the background values are constant. -/
def BackgroundPullback (k : Fin 3) (z : ℝ → ℝ) (t : ℝ) (w : State B) : Prop :=
  let L := fderiv ℝ (translateEvent k z) (t,0)
  (∀ v u, spacetimeMetric w v u = spacetimeMetric x₀ (L v) (L u)) ∧
  0 ≤ lapseShift w 0 ∧ momentum w = 0 ∧ position w = q ∧ impulse w = p

theorem background_pullback_eq {k : Fin 3} {z : ℝ → ℝ} {t : ℝ} {w : State B}
    (hz : DifferentiableAt ℝ z t) (h : BackgroundPullback q p k z t w) :
    w = withL (unitL + deriv z t • Pi.single k.succ 1) x₀ := by
  let v := translateHistory k z (fun _ _ => x₀) t 0
  have pos : 0 ≤ lapseShift v 0 := by
    unfold v
    rw [translateHistory_lapse]
    simp [background, lapseShift, state]
  have reg : IsUnit (cartesian.write (metric v)) := by
    change IsUnit (cartesian.write (cartesian.read 1))
    rw [cartesian.left _ (by simp)]
    exact isUnit_one
  have eq : ∀ i j, spacetimeMetric w i j = spacetimeMetric v i j :=
    fun i j => (h.1 i j).trans (translateHistory_metric k z (fun _ _ => x₀) t 0 hz i j).symm
  obtain ⟨m,l⟩ := metric_data_unique h.2.1 pos reg eq
  exact state_ext l m h.2.2.1 h.2.2.2.1 h.2.2.2.2

variable [Fintype B] (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i))

local notation "D₀" => density H smooth
local notation "A" => constantADM H smooth

/-- The canonical part of Hamilton's equations from (9) on constant
spatial fields. Lapse and shift are held fixed in the test direction. -/
def CanonicalSolution (a b : ℝ) (y : ℝ → State B) : Prop :=
  ∀ t ∈ Set.Ioo a b, ∃ v, HasDerivAt (fun s => strip (y s)) v t ∧
    ∀ u, fderiv ℝ (homogeneous D₀) (y t) (strip u) = theta B u v - theta B v u

/-- Solution covariance and the canonical lift restricted to three
translations of (13). No transformation of perturbed solutions is required. -/
def TranslatedBackground (a b : ℝ) : Prop :=
  ∀ k : Fin 3, ∃ y, CanonicalSolution H smooth a b y ∧
    ∀ t ∈ Set.Icc a b, BackgroundPullback q p k (fun s => pulse a b s ^ 2) t (y t)

/-- Vary the canonical variables at arbitrary fixed homogeneous multipliers. -/
theorem canonical_at (x u : State B) (n : Fin 4 → ℝ) :
    fderiv ℝ (homogeneous D₀) (withL n x) (strip u) =
      n ⬝ᵥ fun i => euler (H i) (fun _ => x) 0 u := by
  change fderiv ℝ (A).energy _ _ = _
  rw [(A).first_energy]
  apply Finset.sum_congr rfl
  intro i _
  rw [constant_multiplier, constant_multiplier, strip_zero, Pi.zero_apply, zero_mul,
    zero_add]
  exact congrArg (n i * ·) (euler_constant (H i) x u 0).symm

theorem static_of_solution (ab : a < b)
    (sol : CanonicalSolution H smooth a b (fun _ => x₀)) (u : State B) :
    fderiv ℝ (homogeneous D₀) x₀ (strip u) = 0 := by
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr ab
  obtain ⟨v,hv,eq⟩ := sol t ht
  have ev := hv.unique (hasDerivAt_const t (strip x₀))
  simpa [ev] using eq u

/-- The three momentum rows of (42). At an interior time where the
translation has nonzero speed, subtract the unshifted background equation
from the translated one. The canonical velocity vanishes in both. -/
theorem momentum_of_translated_background (ab : a < b)
    (sol : CanonicalSolution H smooth a b (fun _ => x₀))
    (cov : TranslatedBackground q p H smooth a b) (k : Fin 3) (u : State B) :
    euler (H k.succ) (fun _ => x₀) 0 u = 0 := by
  let t := (3 * a + b) / 4
  have ht : t ∈ Set.Ioo a b := ⟨by unfold t; linarith, by unfold t; linarith⟩
  have nz : 0 < speed a b t := by
    unfold speed pulse
    exact mul_pos (mul_pos (by norm_num) (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))
      (by unfold t; linarith)
  obtain ⟨y,eq,lift⟩ := cov k
  have path (s) (hs : s ∈ Set.Ioo a b) :
      y s = withL (unitL + speed a b s • Pi.single k.succ 1) x₀ := by
    rw [background_pullback_eq q p (displacement a b s).differentiableAt
      (lift s (Set.Ioo_subset_Icc_self hs)), (displacement a b s).deriv]
  obtain ⟨v,hv,law⟩ := eq t ht
  have zero : HasDerivAt (fun s => strip (y s)) 0 t := by
    apply (hasDerivAt_const t (strip x₀)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [path s hs]
    rfl
  have e := law u
  have rest := lapse_from_background H smooth q p (static_of_solution q p H smooth ab sol) u
  rw [hv.unique zero, path t ht, canonical_at, add_dotProduct, smul_dotProduct,
    unitL, single_one_dotProduct, single_one_dotProduct, rest] at e
  simp only [map_zero, LinearMap.zero_apply, sub_zero, zero_add, smul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left nz.ne'

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
