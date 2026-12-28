module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMActionCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! # Geometric invariance, the ADM representative and boundary terms

Use the pullback of a cylinder as the region for the transformed action.
The canonical comparison allows an endpoint functional and a lateral
integral whose density is bounded independently of the size of the cell.
This comparison on moving regions is an explicit compatibility condition.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

variable {B : Type} [Fintype B] {d : ℕ}

abbrev Region := ℝ → Set Wave
abbrev GeometricAction (B : Type) := Region → History B → ℝ

def preimageRegion (e : Event ≃ Event) (s : Set Wave) : Region :=
  fun t => (fun r => (e (t,r)).2) ⁻¹' s

def regionAction (D : Energy B d) (F : Flux B d) (a b : ℝ) (Ω : Region) (Y : History B) :=
  ∫ t in a..b, (∫ r in Ω t, theta B (Y t r) (deriv (fun u => Y u r) t)) -
    hamiltonian D F (Ω t) (Y t)

variable (P : SliceAction B) (S : GeometricAction B)
    (D : Energy B d) (F : Flux B d) (a b : ℝ) (cell : ℝ → Set Wave)

/-- The part of spacetime diffeomorphism invariance needed here.
Both the region and the fields transform. -/
def GeometricInvariance : Prop :=
  ∀ e, SliceDiffeo e → (∀ p : Event, p.1 = a ∨ p.1 = b → ⇑e =ᶠ[𝓝 p] id) →
    ∀ V > 0, ∀ y : ℝ → State B, ContDiff ℝ ∞ y →
      S (preimageRegion e (cell V)) (P.pull e (fun t _ => y t)) =
        S (fun _ => cell V) (fun t _ => y t)

/-- Exact equality is sufficient when (9) represents the invariant
action on the transformed regions as well as on cylinders. -/
theorem relative_of_exact_action (p2 : GeometricInvariance P S a b cell)
    (p4 : ∀ Ω Y, S Ω Y = regionAction D F a b Ω Y) :
    RelativeInvariance D F a b cell P := by
  intro e de ends _ y w hy hw _ _
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  have eq (z : ℝ → State B) (hz : ContDiff ℝ ∞ z) :
      movedAction D F (cell V) a b e (P.pull e (fun t _ => z t)) =
        action D F (cell V) a b (fun t _ => z t) := by
    have h := p2 e de ends V hV z hz
    rw [p4, p4] at h
    exact h
  rw [eq y hy, eq w hw, sub_self, sub_self, sub_self, mul_zero]

variable {W : Type} [MeasurableSpace W] (surface : ℝ → Measure W)
    [∀ V, IsFiniteMeasure (surface V)]

/-- The area estimate of M8 applies to a lateral flux integrated over
the compact time interval. -/
def BoundarySize : Prop :=
  ∃ A : ℝ, ∀ V > 0, (surface V).real univ ≤ A * V ^ (2 / 3 : ℝ)

def LateralTerm (g : ℝ → ℝ) : Prop :=
  ∃ (K : ℝ) (flux : ℝ → W → ℝ), 0 ≤ K ∧ ∀ V > 0,
    (∀ᵐ r ∂surface V, ‖flux V r‖ ≤ K) ∧ g V = ∫ r, flux V r ∂surface V

theorem lateral_limit (area : BoundarySize surface) {g : ℝ → ℝ} (h : LateralTerm surface g) :
    Tendsto (fun V => V⁻¹ * g V) atTop (𝓝 0) := by
  obtain ⟨A, size⟩ := area
  obtain ⟨K, flux, hk, law⟩ := h
  have lim : Tendsto (fun V : ℝ => K * A * V ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul (K * A)
  apply squeeze_zero_norm' _ lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hv
  obtain ⟨bound, eq⟩ := law V hv
  rw [eq, norm_mul, norm_inv, Real.norm_of_nonneg hv.le]
  calc
    _ ≤ V⁻¹ * (K * (surface V).real univ) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const bound) (inv_nonneg.mpr hv.le)
    _ ≤ V⁻¹ * (K * (A * V ^ (2 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (size V hv) hk) (inv_nonneg.mpr hv.le)
    _ = _ := by
      rw [show -(1 / 3 : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one hv.ne']
      ring

/-- Per-region comparison with (9). The endpoint functional may depend on
volume and on the region. Only the lateral density needs a uniform bound. -/
def ADMComparison : Prop :=
  ∀ e, SliceDiffeo e → (∀ p : Event, p.1 = a ∨ p.1 = b → ⇑e =ᶠ[𝓝 p] id) →
    ∃ E : ℝ → State B → State B → ℝ, ∀ y : ℝ → State B, ContDiff ℝ ∞ y →
      let Y := P.pull e (fun t _ => y t)
      LateralTerm surface (fun V => movedAction D F (cell V) a b e Y -
        S (preimageRegion e (cell V)) Y - E V (y a) (y b))

theorem relative_of_geometric_action (p2 : GeometricInvariance P S a b cell)
    (p4 : ADMComparison P S D F a b cell surface) (area : BoundarySize surface) :
    RelativeInvariance D F a b cell P := by
  intro e de ends _ y w hy hw ha hb
  obtain ⟨E, move⟩ := p4 e de ends
  let i := spatialMove (fun _ => 0)
  have simple : ∀ p : Event, p.1 = a ∨ p.1 = b → ⇑i =ᶠ[𝓝 p] id := by
    intro p _
    exact Eventually.of_forall fun s => by simp [i, spatialMove]
  obtain ⟨C, cyl⟩ := p4 i (spatialMove_smooth contDiff_const) simple
  let err := fun (z : ℝ → State B) V => V⁻¹ *
    (movedAction D F (cell V) a b e (P.pull e (fun t _ => z t)) -
      action D F (cell V) a b (fun t _ => z t) - (E V (z a) (z b) - C V (z a) (z b)))
  have lim (z) (hz : ContDiff ℝ ∞ z) : Tendsto (err z) atTop (𝓝 0) := by
    have h := (lateral_limit surface area (move z hz)).sub (lateral_limit surface area (cyl z hz))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hv
    have fixed : P.pull i (fun t _ => z t) = fun t _ => z t := by
      funext t r
      exact P.rigid 0 _ t r
    simp only [err, fixed, p2 e de ends V hv z hz]
    have same : preimageRegion i (cell V) = fun _ => cell V := by
      funext t
      simp [i, preimageRegion, spatialMove]
    rw [same, movedAction_constant]
    ring
  have h := (lim y hy).sub (lim w hw)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with V
  simp only [err, ha, hb]
  ring

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
