module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMFieldEquations
public import FormalizingStuff.CaldeiraLeggettGravity.ADMLocalTranslations

/-! # From the action of spatial translations to the weak generator law

On the orbit of (13), composition with rigid translations gives spatial
homogeneity. Locality identifies the data on any interval of rigid motion.
The only transformation law used during the intervening motion is the
metric pullback. Covariance of the field equations is a separate premise.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

variable {B : Type} {x : State B}

/-- Physical input about the action of smooth displacements on histories.
Composition and locality are required only on the chosen background.
A rigid translation has identity spatial Jacobian in these coordinates. -/
structure TranslationLift (x : State B) where
  pull : (ℝ → Wave) → History B → History B
  rigid : ∀ (u : Wave) (Y : History B) t r, pull (fun _ => u) Y t r = Y t (r + u)
  compose : ∀ f g : ℝ → Wave, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    pull f (pull g (fun _ _ => x)) = pull (f + g) (fun _ _ => x)
  locality : ∀ f g : ℝ → Wave, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
    ∀ t, f =ᶠ[𝓝 t] g → pull f (fun _ _ => x) t = pull g (fun _ _ => x) t

namespace TranslationLift
variable (L : TranslationLift x)

/-- Every spatial translation fixes the image of the background since it
commutes with the time-dependent translation and fixes the original field. -/
theorem homogeneous_image {f : ℝ → Wave} (df : ContDiff ℝ ∞ f) (t : ℝ) (r : Wave) :
    L.pull f (fun _ _ => x) t r = L.pull f (fun _ _ => x) t 0 := by
  let g : ℝ → Wave := fun _ => r
  have fixed : L.pull g (fun _ _ => x) = fun _ _ => x := by
    funext s u
    exact L.rigid r _ s u
  have comm : L.pull g (L.pull f (fun _ _ => x)) = L.pull f (fun _ _ => x) := by
    rw [L.compose g f contDiff_const df, add_comm, ← L.compose f g df contDiff_const, fixed]
  have atZero := congrFun (congrFun comm t) 0
  simpa only [g, L.rigid, zero_add] using atZero

/-- Where a displacement is locally constant, its pullback agrees with
that of the corresponding rigid translation, including the bath. -/
theorem fixed_on_plateau {f : ℝ → Wave} (df : ContDiff ℝ ∞ f) {t : ℝ} {u : Wave}
    (flat : f =ᶠ[𝓝 t] (fun _ => u)) (r : Wave) : L.pull f (fun _ _ => x) t r = x := by
  rw [L.locality _ _ df contDiff_const t flat, L.rigid]

end TranslationLift

variable (q p : B → ℝ) [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i)) {a b : ℝ}

local notation "x₀" => background q p
local notation "Y₀" => (fun (_ : ℝ) (_ : Wave) => x₀)

/-- Covariance required of the physical lift on (13). Only translations
supported inside the time interval are tested. The metric is needed at
one spatial point, on the nonnegative lapse branch. -/
def TranslationCovariance (L : TranslationLift x₀) (a b : ℝ) : Prop :=
  FieldEquations H smooth a b Y₀ →
    ∀ (k : Fin 3) (z : ℝ → ℝ), ContDiff ℝ ∞ z → tsupport z ⊆ Ioo a b →
      let Y := L.pull (fun t => z t • Pi.single k 1) Y₀
      FieldEquations H smooth a b Y ∧ ∀ t ∈ Ioo a b,
        0 ≤ lapseShift (Y t 0) 0 ∧ ∀ v w, let J := fderiv ℝ (translateEvent k z) (t,0)
          spacetimeMetric (Y t 0) v w = spacetimeMetric x₀ (J v) (J w)

theorem local_translations_of_covariance (L : TranslationLift x₀)
    (p6 : FieldEquations H smooth a b Y₀)
    (cov : TranslationCovariance q p H smooth L a b) :
    LocalTranslatedBackground q p H smooth a b := by
  intro k z dz supp
  let f : ℝ → Wave := fun t => z t • Pi.single k 1
  have df : ContDiff ℝ ∞ f := dz.smul contDiff_const
  let y := fun t => L.pull f Y₀ t 0
  obtain ⟨eq, data⟩ := cov p6 k z dz supp
  have uniform : L.pull f Y₀ = fun t _ => y t := by
    funext t r
    exact L.homogeneous_image df t r
  refine ⟨y, canonical_of_field_equations H smooth ?_, ?_, ?_⟩
  · rw [← uniform]
    exact eq
  · intro t ht
    exact multipliers_of_pullback q p (dz.differentiable (by simp) t)
      (data t ht).1 (data t ht).2
  · intro t _ r hr
    have flat : f =ᶠ[𝓝 t] (fun _ => r • Pi.single k 1) :=
      hr.mono fun s hs => congrArg (· • (Pi.single k 1 : Wave)) hs
    exact congrArg strip (L.fixed_on_plateau df flat 0)

/-- The generator assertion used for (42) follows on the background
from these explicit field equations and translation laws. -/
theorem rigid_generator_of_covariance (ab : a < b) (L : TranslationLift x₀)
    (p6 : FieldEquations H smooth a b Y₀)
    (cov : TranslationCovariance q p H smooth L a b) : RigidGenerator H x₀ :=
  rigid_generator_of_local_translations q p H smooth ab
    (canonical_of_field_equations H smooth p6)
    (local_translations_of_covariance q p H smooth L p6 cov)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
