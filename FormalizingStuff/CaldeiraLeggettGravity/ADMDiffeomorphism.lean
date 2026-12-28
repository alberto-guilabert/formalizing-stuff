module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMFirstVariation
public import FormalizingStuff.CaldeiraLeggettGravity.ADMTranslationOrbit

/-! # Foliation-preserving diffeomorphisms and moving regulators

The geometric action on the field histories is explicit. No formula
for the momentum or bath under a non-rigid transformation is required.
For a translation the spatial regulator moves but its volume is unchanged.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

variable {B : Type} {d : ℕ}

def SliceDiffeo (e : Event ≃ Event) : Prop :=
  ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧ ∀ p, (e p).1 = p.1

def spatialMove (f : ℝ → Wave) : Event ≃ Event where
  toFun p := (p.1, p.2 + f p.1)
  invFun p := (p.1, p.2 - f p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem spatialMove_smooth {f : ℝ → Wave} (df : ContDiff ℝ ∞ f) :
    SliceDiffeo (spatialMove f) :=
  ⟨contDiff_fst.prodMk (contDiff_snd.add (df.comp contDiff_fst)),
   contDiff_fst.prodMk (contDiff_snd.sub (df.comp contDiff_fst)), fun _ => rfl⟩

/-- Kinematics of a local action on ADM histories. Regularity of the
pullback on smooth families and its naturality in the chosen ADM
variables must be checked for a given canonical formulation. -/
structure SliceAction (B : Type) [Fintype B] where
  pull : (Event ≃ Event) → History B → History B
  compose : ∀ e f, SliceDiffeo e → SliceDiffeo f → ∀ Y,
    pull e (pull f Y) = pull (e.trans f) Y
  rigid : ∀ (u : Wave) Y t r, pull (spatialMove (fun _ => u)) Y t r = Y t (r + u)
  local_pull : ∀ e f, SliceDiffeo e → SliceDiffeo f → ∀ Y p,
    (⇑e =ᶠ[𝓝 p] ⇑f) → pull e Y p.1 p.2 = pull f Y p.1 p.2
  regular : ∀ e, SliceDiffeo e → ∀ Y : ℝ → ℝ → State B, ContDiff ℝ ∞ Y.uncurry →
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => pull e (fun t _ => Y p.1 t) p.2 0)
  metric_pull : ∀ e, SliceDiffeo e → ∀ (x : State B), 0 ≤ lapseShift x 0 →
    ∀ p : Event, let w := pull e (fun _ _ => x) p.1 p.2
                 let J := fderiv ℝ e p
                 0 ≤ lapseShift w 0 ∧ ∀ u v, spacetimeMetric w u v = spacetimeMetric x (J u) (J v)

variable [Fintype B]

namespace SliceAction
variable (P : SliceAction B)

theorem compose_move {f g : ℝ → Wave} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (Y : History B) : P.pull (spatialMove f) (P.pull (spatialMove g) Y) =
      P.pull (spatialMove (f + g)) Y := by
  rw [P.compose _ _ (spatialMove_smooth df) (spatialMove_smooth dg)]
  have he : (spatialMove f).trans (spatialMove g) = spatialMove (f + g) := by
    ext p <;> simp [spatialMove, add_assoc]
  rw [he]

theorem local_move {f g : ℝ → Wave} (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g)
    (Y : History B) {t : ℝ} (eq : f =ᶠ[𝓝 t] g) :
    P.pull (spatialMove f) Y t = P.pull (spatialMove g) Y t := by
  funext r
  apply P.local_pull _ _ (spatialMove_smooth df) (spatialMove_smooth dg) Y (t,r)
  filter_upwards [eq.comp_tendsto (continuous_fst.tendsto (t,r))] with p hp
  change f p.1 = g p.1 at hp
  simp [spatialMove, hp]

def lift (x : State B) : TranslationLift x where
  pull f := P.pull (spatialMove f)
  rigid := P.rigid
  compose _ _ df dg := P.compose_move df dg _
  locality _ _ df dg _ eq := P.local_move df dg _ eq

/-- Commutation with rigid translations applies also to the varied histories. -/
theorem spatially_constant {f : ℝ → Wave} (df : ContDiff ℝ ∞ f)
    (y : ℝ → State B) :
    P.pull (spatialMove f) (fun t _ => y t) =
      fun t _ => P.pull (spatialMove f) (fun s _ => y s) t 0 := by
  funext t r
  let g : ℝ → Wave := fun _ => r
  have fixed : P.pull (spatialMove g) (fun s _ => y s) = fun s _ => y s := by
    funext s u
    exact P.rigid r _ s u
  have comm := P.compose_move (f := g) contDiff_const df (fun s _ => y s)
  rw [add_comm, ← P.compose_move df (show ContDiff ℝ ∞ g from contDiff_const), fixed] at comm
  simpa only [g, P.rigid, zero_add] using congrFun (congrFun comm t) 0

theorem undo {f : ℝ → Wave} (df : ContDiff ℝ ∞ f) (Y : History B) :
    P.pull (spatialMove (-f)) (P.pull (spatialMove f) Y) = Y := by
  rw [P.compose_move (f := -f) df.neg df, neg_add_cancel]
  funext t r
  exact (P.rigid 0 Y t r).trans (by rw [add_zero])

end SliceAction

variable (D : Energy B d) (F : Flux B d) (s : Set Wave) (a b : ℝ)

/-- Integrate (9) on the preimage of the spacetime cylinder. -/
def movedAction (e : Event ≃ Event) (Y : History B) :=
  ∫ t in a..b, let region := (fun r => (e (t,r)).2) ⁻¹' s
              (∫ r in region, theta B (Y t r) (deriv (fun u => Y u r) t)) -
                hamiltonian D F region (Y t)

theorem movedAction_constant (f : ℝ → Wave) (y : ℝ → State B) :
    movedAction D F s a b (spatialMove f) (fun t _ => y t) =
      action D F s a b (fun t _ => y t) := by
  unfold movedAction action
  apply intervalIntegral.integral_congr
  intro t _
  have vol : volume.real ((fun r => (spatialMove f (t,r)).2) ⁻¹' s) = volume.real s := by
    change (volume ((fun r => r + f t) ⁻¹' s)).toReal = _
    rw [measure_preimage_add_right]
    rfl
  simp only [hamiltonian_constant, setIntegral_const, vol]

/-- A relative form of P2 in the ADM variables of P4. Compare the two
actions only for spatial translations on histories with the same endpoint data. The region and
fields transform together, and a subextensive defect is allowed. -/
def RelativeInvariance (cell : ℝ → Set Wave) (P : SliceAction B) : Prop :=
  ∀ e, SliceDiffeo e →
    (∀ p : Event, p.1 = a ∨ p.1 = b → ⇑e =ᶠ[𝓝 p] id) →
    (∃ f : ℝ → Wave, ContDiff ℝ ∞ f ∧ e = spatialMove f) →
    ∀ y w : ℝ → State B, ContDiff ℝ ∞ y → ContDiff ℝ ∞ w → y a = w a → y b = w b →
    let defect := fun V (Y : History B) =>
      movedAction D F (cell V) a b e (P.pull e Y) - action D F (cell V) a b Y
    Tendsto (fun V => V⁻¹ * (defect V (fun t _ => y t) - defect V (fun t _ => w t)))
      atTop (𝓝 0)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
