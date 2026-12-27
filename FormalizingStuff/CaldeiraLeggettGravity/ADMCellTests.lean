module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMEndpointLangevin
import Mathlib.Tactic.NormNum

/-! # From volume-normalized homogeneous tests to the concrete ADM cells

On constant fields the divergence in (11) vanishes. The action and
energy in the cell tests therefore agree with the regulated integrals.
The symmetry test allows a subextensive defect, including the bounded
surface flux of `CellFamily.invariant_of_flux`.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum TensorProjection

variable {B : Type} [Fintype B] {d : ℕ} (D : Energy B d) (F : Flux B d)
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ}

/-- Spatial cells with their physical volume measure. -/
def waveCells : CellFamily Wave := ⟨volume,cell,vol⟩

local notation "C" => waveCells cell vol

theorem wave_action (a b V : ℝ) (γ : ℝ → State B) :
    (C).action (homogeneous D) (theta B) a b V γ =
      action D F (cell V) a b (fun t _ => γ t) := by
  rw [action_constant]
  simp only [CellFamily.action, waveCells, setIntegral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul]

/-- Restrict the normalized action defect to an affine path, including
the reflected time argument in the reversal test. -/
theorem affine_on_cell (T : State B →ₗ[ℝ] State B) (σ : ℝ)
    (inv : (C).Invariant (homogeneous D) (theta B) T σ a b) (y v : State B) :
    action D F (cell 1) a b (fun t _ => T (y + CellFamily.timeArg σ a b t • v)) =
      action D F (cell 1) a b (fun t _ => y + t • v) := by
  apply equal_on_cell F D cell vol
  have lim := inv (fun t => y + t • v) (fun _ =>
    contDiff_const.add (contDiff_id.smul contDiff_const))
  simp only [wave_action D F cell vol] at lim
  exact lim

/-- The physical P8 test can use the energy integrated over each cell
and fixed velocity there. The unsplit bath is used before any shear. -/
theorem stability_on_cells (x : State B)
    (p8 : (C).Stable (homogeneous D) x (gravity B) (liftSpace (geometry B)))
    (u v : B → ℝ) (ne : u ≠ 0 ∨ v ≠ 0) (π : ℝ → Metric)
    (fix : Fixed (homogeneous D) x (gravity B).toContinuousLinearMap (state 0 0 0 u v) π) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
      hamiltonian D F (cell V) (fun _ => x + r • state 0 0 0 u v + gravity B (π r)))) 0)
        atTop (𝓝 c) := by
  have graphZero : liftGraph (geometry B) = 0 := by
    ext i k
    have e : liftGraph (geometry B) *ᵥ Pi.single k 1 = 0 := liftGraph_apply _ _
    simpa using congrFun e i
  have mem : state 0 0 0 u v ∈ liftSpace (geometry B) := by
    refine ⟨(u,v),?_⟩
    change (liftFrame (geometry B)).bath u v = _
    rw [lift_bath, graphZero, transpose_zero, zero_mulVec, neg_zero]
  have nz : state 0 0 0 u v ≠ 0 := by
    intro e
    exact ne.elim (fun h => h (congrArg position e)) (fun h => h (congrArg impulse e))
  have stable := (C).stability ((homogeneous_smooth D).differentiable (by norm_num)) p8
  obtain ⟨c,hc,lim⟩ := stable _ mem nz π fix
  refine ⟨c,hc,lim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  simp only [hamiltonian_constant, vol V hV]

variable (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i)) (q p : B → ℝ)

local notation "D₀" => density H smooth
local notation "x₀" => background q p

/-- Only the fixed-endpoint pulse is needed from the background equation. -/
theorem pulse_on_cell (ab : a < b)
    (rest : (C).DirichletStationary (homogeneous D₀) (theta B) x₀ a b) (y : State B) :
    deriv (fun r => action D₀ F (cell 1) a b
      (fun t _ => trial x₀ y 0 (pulse a b) 0 r t)) 0 = 0 := by
  have static := (C).stationary_of_action (homogeneous_smooth D₀) ab rest
  have eq := lapse_from_background H smooth q p (fun u => static (strip u)) y
  have hf : ContDiff ℝ 2 (pulse a b) := by unfold pulse; fun_prop
  rw [trial_derivative H smooth F (cell 1) ab x₀ y 0 (w := 0) hf contDiff_const
    (endpoints a b).1 (endpoints a b).2.1, eq]
  simp

theorem independent_multipliers (k : Fin 4) :
    ∃ u, (constantADM H smooth).jet u = 0 ∧
      ∀ i, (constantADM H smooth).multiplier i u = if i = k then 1 else 0 := by
  refine ⟨withL (Pi.single k 1) 0,?_,?_⟩
  · change (constantADM H smooth).jet (0 : State B) = 0
    exact map_zero _
  · intro i
    rw [constant_multiplier]
    exact Pi.single_apply _ _ _

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace G] [ContinuousInv G] [CompactSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G → State B ≃L[ℝ] State B)
    (mul : ∀ g h x, ρ g (ρ h x) = ρ (g * h) x)
    (orbit : ∀ x, Continuous fun g => ρ g x)
    (R : G →* Tensor) (rot : ∀ g, R g ∈ SO)
    (onto : ∀ r ∈ SO, ∃ g, R g = r)
    (geom : ∀ g x, metric (ρ g x) = rotateMetric (R g) (metric x))

variable [MeasurableInv G] [IsInvInvariant μ] [DecidableEq B]

include mul onto in
/-- The normalized action and energy tests of the canonical theorem on
physical cells suffice for the endpoint charts. Full stationarity here
also gives the background constraints by pure multiplier variations.
The regulated time-dependent translation test is explicit. -/
theorem langevin_of_cell_tests
    {a b : ℝ} (ab : a < b) (bg : ∀ g, ρ g x₀ = x₀)
    (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)
    (inv : ∀ g, (C).Invariant (homogeneous D₀) (theta B)
      (ρ g).toLinearEquiv.toLinearMap 1 a b)
    (T : State B →ₗ[ℝ] State B) (tx : T x₀ = x₀) (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ g y, T (ρ g y) = ρ g (T y))
    (rev : (C).Invariant (homogeneous D₀) (theta B) T (-1) a b)
    (rest : (C).DirichletStationary (homogeneous D₀) (theta B) x₀ a b)
    (pull : ∀ (k : Fin 3) y, ∀ᶠ r : ℝ in 𝓝 0,
      let path := fun t (_ : Wave) => trial x₀ y k (speed a b) 0 r t
      Tendsto (fun V => V⁻¹ * (action D₀ F (cell V) a b
        (translateHistory k (fun t => pulse a b t ^ 2) path) -
        action D₀ F (cell V) a b path)) atTop (𝓝 0))
    (p8 : (C).Stable (homogeneous D₀) x₀ (gravity B) (liftSpace (geometry B)))
    (p0 : IsUnit (spinBlock D₀ x₀ spinZero).det) (p2 : IsUnit (spinBlock D₀ x₀ spinTwo).det) :
    (∀ y, fderiv ℝ (homogeneous D₀) x₀ y = 0) ∧
    (∀ k, H k (canonicalJet (constantJet d x₀)) = 0) ∧
    BulkDecomposition D₀ x₀ (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) ∧
    (∀ y k, (D₀).first (constantJet d x₀) (constantJet d y) k = 0) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
    SpinLangevin μ (homogeneous D₀) x₀ T (tensorPart μ ρ orbit R rot geom)
      (cartesian.read.comp spinTwo) := by
  have static := (C).stationary_of_action (homogeneous_smooth D₀) ab rest
  have constraints := (constantADM H smooth).background_constraints (b := x₀)
    static (independent_multipliers H smooth)
  refine ⟨static,constraints,?_⟩
  apply endpoint_langevin H smooth F q p μ ρ mul orbit R rot onto geom cell vol ab bg l
    ?_ T tx sq tl tm comm ?_ (pulse_on_cell F cell vol H smooth q p ab rest) pull
    (stability_on_cells D₀ F cell vol x₀ p8) p0 p2
  · intro g y v
    have h := affine_on_cell D₀ F cell vol _ 1 (inv g) y v
    simp only [CellFamily.timeArg, ite_true] at h
    exact h
  · intro y v
    simpa only [CellFamily.timeArg, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)] using
      affine_on_cell D₀ F cell vol T (-1) rev y v

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
