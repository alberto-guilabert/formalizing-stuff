module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMDirichlet
public import FormalizingStuff.CaldeiraLeggettGravity.SpinFrame

/-! # The constant-field chart and the duals of the spin momentum columns

The two ADM presentations agree on constant fields. Only the canonical
coordinates enter the jet. The dual readout for momentum columns j is
jᵀ times the Cartesian metric, even when the columns are not orthonormal.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField

variable {B : Type} [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i))

/-- Restrict the finite-jet density to spatially constant states. -/
def constantADM : ADM (State B) (CanonJets B d) where
  jet := (density H smooth).jet.comp (constantJet d)
  multiplier i := ((density H smooth).multiplier i).comp (constantJet d)
  constraint := H
  regular := smooth

local notation "A" => constantADM H smooth

theorem constant_energy : (A).energy = homogeneous (density H smooth) := rfl

theorem constant_multiplier (i) (x : State B) : (A).multiplier i x = lapseShift x i :=
  congrArg (fun y => lapseShift y i) (value_constant (d := d) x)

theorem constant_value (x : State B) (i : Canon B) : (A).jet x (i,0) = x (.inr i) :=
  congrFun (value_constant (d := d) x) (.inr i)

theorem constant_strip (x : State B) : (A).jet (strip x) = (A).jet x := rfl

/-- The unsplit chart of (9) with all six metric coordinates. -/
theorem constant_chart : (A).CanonicalChart (theta B) (liftFrame (geometry B)) := by
  have val (h) : metric (geometry B h) = h := rfl
  have zero (h y) : theta B (geometry B h) y = 0 := by
    change (0 : Metric) ⬝ᵥ metric y + (0 : B → ℝ) ⬝ᵥ position y = 0
    simp
  have vanish (x : State B) (hx : (A).jet x = 0) : strip x = 0 := by
    funext i
    rcases i with i | i
    · rfl
    · exact (constant_value H smooth x i).symm.trans (congrFun hx (i,0))
  refine ⟨lift_pairing _ val zero, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨h,q,π,p,e⟩ := lift_covers _ val (fun _ => rfl) (strip x) (strip_zero x)
    exact ⟨h,q,π,p,by rw [e, constant_strip]⟩
  · intro h q π p j
    rw [constant_multiplier]
    change (0 : ℝ) + 0 + 0 + 0 = 0
    simp
  · intro x hx l
    funext i
    rcases i with i | i
    · exact (constant_multiplier H smooth i x).symm.trans (l i)
    · exact congrFun (vanish x hx) (.inr i)
  · intro x hx u
    rw [← strip_theta x u, ← strip_theta u x, vanish x hx]
    simp

variable {C : Type} [Fintype C] [DecidableEq C] (j : (C → ℝ) →ₗ[ℝ] Metric)

/-- Evaluation of the zero-order metric against the given spin columns. -/
def dualMetric (j : (C → ℝ) →ₗ[ℝ] Metric) (B : Type) (d : ℕ) : CanonJets B d →ₗ[ℝ] C → ℝ :=
  (LinearMap.toMatrix' j)ᵀ.mulVecLin.comp
    ({ toFun := fun u i => u (.inl i,0)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : CanonJets B d →ₗ[ℝ] Metric)

theorem dualMetric_apply (x : State B) :
    dualMetric j B d ((A).jet x) = (LinearMap.toMatrix' j)ᵀ *ᵥ metric x := by
  change _ *ᵥ (fun i => (A).jet x (.inl i,0)) = _
  simp_rw [constant_value]
  rfl

theorem dualMetric_pair (v) (x : State B) :
    theta B (((gravity B).comp j) v) x = v ⬝ᵥ dualMetric j B d ((A).jet x) := by
  rw [LinearMap.comp_apply, theta_gravity, dualMetric_apply, dotProduct_transpose_mulVec,
    LinearMap.toMatrix'_mulVec, dotProduct_comm]

theorem dualMetric_even (T : State B →ₗ[ℝ] State B) (tm : ∀ y, metric (T y) = metric y)
    (x : State B) : dualMetric j B d ((A).jet (T x)) = (1 : ℝ) • dualMetric j B d ((A).jet x) := by
  rw [dualMetric_apply, dualMetric_apply, tm, one_smul]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
