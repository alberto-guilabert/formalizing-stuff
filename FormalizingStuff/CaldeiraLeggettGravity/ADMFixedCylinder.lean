module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMHomogeneousTheorem

/-! # The translation argument using only the fixed unit cylinder in (9)

A geometric density on a homogeneous history is spatially constant by
rigid naturality. A moving cell of the same volume therefore gives exactly
the same integral. Only the geometric action is needed on that cell.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum

variable {B : Type} [Fintype B] {d : ℕ}

abbrev SpacetimeDensity (B : Type) := History B → Event → ℝ

variable (L : SpacetimeDensity B) (a b : ℝ)

/-- The spacetime action before passage to ADM variables. -/
def geometricIntegral : GeometricAction B :=
  fun Ω Y => ∫ t in a..b, ∫ r in Ω t, L Y (t,r)

/-- Rigid spatial covariance of a local density in Cartesian coordinates.
The Jacobian of the rigid change of coordinates is the identity. -/
def RigidDensity : Prop :=
  ∀ (u : Wave) (Y : History B) (t : ℝ) (r : Wave),
    L (fun s z => Y s (z + u)) (t,r) = L Y (t,r + u)

omit [Fintype B] in
theorem geometric_fixed_volume (rigid : RigidDensity L) (y : ℝ → State B)
    (s : Set Wave) (f : ℝ → Wave) :
    geometricIntegral L a b (preimageRegion (spatialMove f) s) (fun t _ => y t) =
      geometricIntegral L a b (fun _ => s) (fun t _ => y t) := by
  have const (t : ℝ) (r : Wave) :
      L (fun s _ => y s) (t,r) = L (fun s _ => y s) (t,0) := by
    simpa only [zero_add] using (rigid r (fun s _ => y s) t 0).symm
  unfold geometricIntegral
  apply intervalIntegral.integral_congr
  intro t _
  have vol : volume.real (preimageRegion (spatialMove f) s t) = volume.real s := by
    change (volume ((fun r => r + f t) ⁻¹' s)).toReal = _
    rw [measure_preimage_add_right]
    rfl
  have eq : (fun r => L (fun s _ => y s) (t,r)) = fun _ => L (fun s _ => y s) (t,0) :=
    funext (const t)
  dsimp only
  rw [eq, setIntegral_const, setIntegral_const, vol]

variable (D : Energy B d) (F : Flux B d) (cell : ℝ → Set Wave)
    (vol : ∀ V > 0, volume.real (cell V) = V) (P : SliceAction B)

/-- Fixed-cylinder content of the canonical formulation. A common
Dirichlet endpoint term cancels under transformations fixing both ends.
The divergence of (11) already vanishes in the homogeneous action. -/
def CylinderADM : Prop :=
  ∃ E : State B → State B → ℝ, ∀ y : ℝ → State B, ContDiff ℝ ∞ y →
    action D F (cell 1) a b (fun t _ => y t) =
      geometricIntegral L a b (fun _ => cell 1) (fun t _ => y t) + E (y a) (y b)

include vol in
theorem cylinder_translation (rigid : RigidDensity L)
    (p2 : GeometricInvariance P (geometricIntegral L a b) a b cell)
    (p4 : CylinderADM L a b D F cell) : RelativeInvariance D F a b cell P := by
  rintro _ de ends ⟨f,df,rfl⟩ y w hy hw _ _
  obtain ⟨E,compare⟩ := p4
  have fixed : fixesEnds a b f := by
    intro t ht
    have tend : Tendsto (fun s : ℝ => (s,(0 : Wave))) (𝓝 t) (𝓝 (t,0)) :=
      (continuous_id.prodMk continuous_const).tendsto t
    filter_upwards [(ends (t,0) ht).comp_tendsto tend] with s hs
    change spatialMove f (s,0) = (s,0) at hs
    simpa [spatialMove] using congrArg Prod.snd hs
  have equal (z) (hz : ContDiff ℝ ∞ z) : timeAction D a b (moved P f z) = timeAction D a b z := by
    have eq := p2 _ de ends 1 one_pos z hz
    rw [P.spatially_constant df, geometric_fixed_volume L a b rigid] at eq
    change geometricIntegral L a b (fun _ => cell 1) (fun t _ => moved P f z t) = _ at eq
    have hm := compare _ (moved_smooth P df hz)
    rw [moved_endpoint P df fixed _ a (.inl rfl), moved_endpoint P df fixed _ b (.inr rfl),
      eq, ← compare _ hz, action_constant, action_constant, vol 1 one_pos, one_mul, one_mul] at hm
    exact hm
  have same (z) (hz : ContDiff ℝ ∞ z) (V : ℝ) :
      movedAction D F (cell V) a b (spatialMove f) (P.pull (spatialMove f) (fun t _ => z t)) =
        action D F (cell V) a b (fun t _ => z t) := by
    rw [P.spatially_constant df, movedAction_constant, action_constant, action_constant]
    exact congrArg (volume.real (cell V) * ·) (equal z hz)
  apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
  filter_upwards with V
  rw [same y hy, same w hw, sub_self, sub_self, sub_self, mul_zero]

/-- Linear case of the paper. Neither the ADM action nor its boundary
decomposition is assumed on a moving regulator. -/
theorem homogeneous_of_fixed_cylinder
    (H : Fin 4 → CanonJets B d → ℝ) (smooth : ∀ i, ContDiff ℝ 2 (H i))
    (q p : B → ℝ) (R : FieldSymmetries B) (ab : a < b)
    (bg : ∀ g, R.ρ g (background q p) = background q p)
    (tx : R.T (background q p) = background q p)
    (sym : R.Invariance (density H smooth) F (cell 1) a b)
    (p6 : FieldEquations H smooth a b (fun _ _ => background q p))
    (p8 : StableRays (density H smooth) F cell (background q p))
    (k0 : CorrectedKinetic (density H smooth) F cell (background q p) spinZero)
    (k2 : CorrectedKinetic (density H smooth) F cell (background q p) spinTwo)
    (rigid : RigidDensity L)
    (p2 : GeometricInvariance P (geometricIntegral L a b) a b cell)
    (p4 : CylinderADM L a b (density H smooth) F cell)
    (size : ∀ V > 0, volume.real (cell V) = V) :
    HomogeneousLaws H smooth F cell q p R :=
  homogeneous_of_relative_action H smooth F cell q p R ab size bg tx sym p6 p8 k0 k2 P
    (cylinder_translation L a b _ F cell size P rigid p2 p4)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
