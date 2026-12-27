module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMDirichlet
import Mathlib.Tactic.Ring

/-! # The ADM metric under time-dependent spatial translations

Use the pullback along (t,y) ↦ (t,y+z(t)eₖ) and the spatial one-forms
dyⁱ+Nⁱdt. This fixes the shift sign in `translateHistory`. The metric
does not determine the action on the canonical momenta or the bath.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability SpatialMomentum

variable {B : Type} (k : Fin 3) (z : ℝ → ℝ)

abbrev Event := ℝ × Wave

def translateEvent : Event ≃ Event where
  toFun p := (p.1, p.2 + z p.1 • Pi.single k 1)
  invFun p := (p.1, p.2 - z p.1 • Pi.single k 1)
  left_inv p := by simp
  right_inv p := by simp

theorem translateEvent_smooth {n : WithTop ℕ∞} (hz : ContDiff ℝ n z) :
    ContDiff ℝ n (translateEvent k z) ∧ ContDiff ℝ n (translateEvent k z).symm :=
  ⟨contDiff_fst.prodMk (contDiff_snd.add ((hz.comp contDiff_fst).smul contDiff_const)),
   contDiff_fst.prodMk (contDiff_snd.sub ((hz.comp contDiff_fst).smul contDiff_const))⟩

theorem translateEvent_tangent (p v : Event) (hz : DifferentiableAt ℝ z p.1) :
    fderiv ℝ (translateEvent k z) p v =
      (v.1, v.2 + v.1 • (deriv z p.1 • (Pi.single k 1 : Wave))) := by
  have dt : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ Wave) p := hasFDerivAt_fst
  have dy : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ Wave) p := hasFDerivAt_snd
  have h := dt.prodMk (dy.add ((hz.hasFDerivAt.comp p dt).smul_const
    (Pi.single k 1 : Wave)))
  refine (congrArg (fun L : Event →L[ℝ] Event => L v) h.fderiv).trans ?_
  have e : fderiv ℝ z p.1 v.1 = v.1 • deriv z p.1 := by
    change _ = v.1 • fderiv ℝ z p.1 1
    rw [← map_smul, smul_eq_mul, mul_one]
  change (v.1, v.2 + fderiv ℝ z p.1 v.1 • (Pi.single k 1 : Wave)) = _
  rw [e, smul_assoc]

def shift (x : State B) : Wave := fun i => lapseShift x i.succ

/-- Spacetime metric on two tangent vectors in the ADM variables of (9). -/
def spacetimeMetric (x : State B) (v w : Event) : ℝ :=
  (v.2 + v.1 • shift x) ⬝ᵥ cartesian.write (metric x) *ᵥ (w.2 + w.1 • shift x) -
    lapseShift x 0 ^ 2 * v.1 * w.1

theorem translateHistory_shift (y : ℝ → Wave → State B) (t : ℝ) (r : Wave) :
    shift (translateHistory k z y t r) =
      shift (y t (r + z t • Pi.single k 1)) + deriv z t • Pi.single k 1 := by
  funext i
  simp [translateHistory, shift, lapseShift, withL, Pi.single_apply]

theorem translateHistory_lapse (y : ℝ → Wave → State B) (t : ℝ) (r : Wave) :
    lapseShift (translateHistory k z y t r) 0 =
      lapseShift (y t (r + z t • Pi.single k 1)) 0 := by
  simp [translateHistory, lapseShift, withL]

/-- Pull back the spacetime metric by the actual derivative of the map. -/
theorem translateHistory_metric (y : ℝ → Wave → State B) (t : ℝ) (r : Wave)
    (hz : DifferentiableAt ℝ z t) (v w : Event) :
    let p := translateEvent k z (t,r)
    let L := fderiv ℝ (translateEvent k z) (t,r)
    spacetimeMetric (translateHistory k z y t r) v w = spacetimeMetric (y p.1 p.2) (L v) (L w) := by
  dsimp only
  rw [translateEvent_tangent k z _ v hz, translateEvent_tangent k z _ w hz,
    spacetimeMetric, spacetimeMetric, translateHistory_shift, translateHistory_lapse]
  simp only [smul_add, ← add_assoc, add_right_comm v.2 (v.1 • shift _),
    add_right_comm w.2 (w.1 • shift _)]
  rfl

/-- Spatial, mixed and time components determine the ADM data in turn. -/
theorem metric_data_unique {u v : State B}
    (hu : 0 ≤ lapseShift u 0) (hv : 0 ≤ lapseShift v 0)
    (reg : IsUnit (cartesian.write (metric v)))
    (eq : ∀ a b, spacetimeMetric u a b = spacetimeMetric v a b) :
    metric u = metric v ∧ lapseShift u = lapseShift v := by
  have spatial : cartesian.write (metric u) = cartesian.write (metric v) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    apply dotProduct_eq
    intro a
    rw [dotProduct_comm _ a, dotProduct_comm _ a]
    simpa [spacetimeMetric] using eq (0,a) (0,Pi.single i 1)
  have mixed : shift u = shift v := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr reg
    apply dotProduct_eq
    intro a
    rw [dotProduct_comm _ a, dotProduct_comm _ a]
    simpa [spacetimeMetric, spatial] using eq (0,a) (1,0)
  have time : lapseShift u 0 = lapseShift v 0 := by
    apply (sq_eq_sq₀ hu hv).mp
    simpa [spacetimeMetric, spatial, mixed] using eq (1,0) (1,0)
  refine ⟨by simpa only [cartesian.right] using congrArg cartesian.read spatial,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => exact time
  | succ i => exact congrFun mixed i

theorem translateHistory_fixed (y : ℝ → Wave → State B) {t : ℝ}
    (h : z t = 0) (d : deriv z t = 0) : translateHistory k z y t = y t := by
  funext r
  simp only [translateHistory, h, d, zero_smul, add_zero]
  funext i
  rcases i with i|i <;> rfl

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
