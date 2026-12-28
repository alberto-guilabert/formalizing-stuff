module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMDiffeomorphism
import Mathlib.Tactic.Linarith

/-! # Transport of the ADM field equations by action invariance

Pull an arbitrary variation of the translated solution back by the inverse
diffeomorphism. The two endpoint conditions and the equality of relative
actions suffice to transfer stationarity in both canonical and multiplier
directions. No equations for a translated solution are assumed.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

variable {B : Type} [Fintype B] {d : ℕ} (P : SliceAction B) {a b : ℝ}

def fixesEnds (a b : ℝ) (f : ℝ → Wave) : Prop :=
  ∀ t, t = a ∨ t = b → f =ᶠ[𝓝 t] (fun _ => 0)

def moved (f : ℝ → Wave) (y : ℝ → State B) : ℝ → State B :=
  fun t => P.pull (spatialMove f) (fun s _ => y s) t 0

theorem moved_smooth {f : ℝ → Wave} (df : ContDiff ℝ ∞ f)
    {y : ℝ → State B} (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (moved P f y) := by
  have sm := P.regular _ (spatialMove_smooth df) (fun _ => y) (hy.comp contDiff_snd)
  exact sm.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

theorem moved_endpoint {f : ℝ → Wave} (df : ContDiff ℝ ∞ f) (ends : fixesEnds a b f)
    (y : ℝ → State B) (t : ℝ) (ht : t = a ∨ t = b) : moved P f y t = y t := by
  unfold moved
  rw [P.local_move df contDiff_const _ (ends t ht), P.rigid]

theorem moved_inverse {f : ℝ → Wave} (df : ContDiff ℝ ∞ f) (y : ℝ → State B) :
    moved P (-f) (moved P f y) = y := by
  have eq := P.undo df (fun s _ => y s)
  rw [P.spatially_constant df] at eq
  exact funext fun t => congrFun (congrFun eq t) 0

variable (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    (D : Energy B d) (F : Flux B d)

def timeAction (a b : ℝ) (y : ℝ → State B) :=
  ∫ t in a..b, theta B (y t) (deriv y t) - homogeneous D (y t)

include vol in
theorem relative_translation (inv : RelativeInvariance D F a b cell P)
    {f : ℝ → Wave} (df : ContDiff ℝ ∞ f) (ends : fixesEnds a b f)
    {y w : ℝ → State B} (hy : ContDiff ℝ ∞ y) (hw : ContDiff ℝ ∞ w)
    (ha : y a = w a) (hb : y b = w b) :
    timeAction D a b (moved P f y) - timeAction D a b (moved P f w) =
      timeAction D a b y - timeAction D a b w := by
  have fix (p : Event) (ht : p.1 = a ∨ p.1 = b) : ⇑(spatialMove f) =ᶠ[𝓝 p] id := by
    filter_upwards [(ends _ ht).comp_tendsto (continuous_fst.tendsto p)] with u hu
    change f u.1 = 0 at hu
    simp [spatialMove, hu]
  have lim := inv _ (spatialMove_smooth df) fix ⟨f,df,rfl⟩ y w hy hw ha hb
  have zero : Tendsto (fun _ : ℝ =>
      (timeAction D a b (moved P f y) - timeAction D a b y) -
      (timeAction D a b (moved P f w) - timeAction D a b w)) atTop (𝓝 0) := by
    apply lim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    rw [P.spatially_constant df y, P.spatially_constant df w, movedAction_constant,
      movedAction_constant, action_constant, action_constant, action_constant, action_constant,
      vol V hV, ← mul_sub, ← mul_sub, ← mul_sub, inv_mul_cancel_left₀ hV.ne']
    rfl
  have e := tendsto_nhds_unique tendsto_const_nhds zero
  linarith only [e]

variable (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i))
local notation "D₀" => density H smooth

include vol in
theorem field_translation (ab : a < b) (inv : RelativeInvariance D₀ F a b cell P)
    {f : ℝ → Wave} (df : ContDiff ℝ ∞ f) (ends : fixesEnds a b f)
    {y : ℝ → State B} (hy : ContDiff ℝ ∞ y)
    (eq : FieldEquations H smooth a b (fun t _ => y t)) :
    FieldEquations H smooth a b (P.pull (spatialMove f) (fun t _ => y t)) := by
  rw [P.spatially_constant df]
  apply field_of_stationary (moved P f y) H smooth ab (moved_smooth P df hy)
  intro Y hY base bd
  have neg : ContDiff ℝ ∞ (-f) := df.neg
  have fixed : fixesEnds a b (-f) := by
    intro t ht
    filter_upwards [ends t ht] with s hs
    simp [hs]
  let Z := fun r => moved P (-f) (Y r)
  have hz : ContDiff ℝ ∞ Z.uncurry := P.regular _ (spatialMove_smooth neg) Y hY
  have origin : Z 0 = y := by unfold Z; rw [base, moved_inverse P df]
  have ok (r) : Z r a = y a ∧ Z r b = y b := by
    unfold Z
    rw [moved_endpoint P neg fixed _ a (.inl rfl), moved_endpoint P neg fixed _ b (.inr rfl),
      (bd r).1, (bd r).2, moved_endpoint P df ends _ a (.inl rfl),
      moved_endpoint P df ends _ b (.inr rfl)]
    exact ⟨rfl,rfl⟩
  have zero := stationary_of_field y H smooth ab hy eq Z hz origin ok
  have id (r) : timeAction D₀ a b (Y r) =
      timeAction D₀ a b (Z r) - timeAction D₀ a b y + timeAction D₀ a b (moved P f y) := by
    have hr : ContDiff ℝ ∞ (Y r) := hY.comp ((contDiff_const (c := r)).prodMk contDiff_id)
    have same := relative_translation P cell vol D₀ F inv neg fixed hr
      (moved_smooth P df hy) (bd r).1 (bd r).2
    rw [moved_inverse P df] at same
    exact (sub_eq_iff_eq_add.mp same.symm)
  change HasDerivAt (fun r => timeAction D₀ a b (Y r)) 0 0
  simp_rw [id]
  exact (zero.sub_const _).add_const _

include vol in
/-- Derive the covariance input of the short-translation argument. -/
theorem translation_covariance_of_action (ab : a < b)
    (inv : RelativeInvariance D₀ F a b cell P) (q p : B → ℝ) :
    TranslationCovariance q p H smooth (P.lift (background q p)) a b := by
  intro eq k z dz supp
  let f : ℝ → Wave := fun t => z t • Pi.single k 1
  have df : ContDiff ℝ ∞ f := dz.smul contDiff_const
  have ends : fixesEnds a b f := by
    intro t ht
    have nt : t ∉ tsupport z := fun h => (show t ∉ Ioo a b by rcases ht with rfl|rfl <;> simp)
      (supp h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp nt] with s hs
    change z s = 0 at hs
    simp [f, hs]
  refine ⟨field_translation P cell vol F H smooth ab inv df ends contDiff_const eq, ?_⟩
  intro t _
  exact P.metric_pull _ (spatialMove_smooth df) (background q p)
    (by simp [background, lapseShift, state]) (t,0)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
