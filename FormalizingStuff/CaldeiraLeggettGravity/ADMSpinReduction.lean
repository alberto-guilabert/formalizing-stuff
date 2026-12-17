module

public import FormalizingStuff.CaldeiraLeggettGravity.ProjectedReduction

/-! # Separate homogeneous scalar and tensor Caldeira–Leggett reductions -/

@[expose] public section
noncomputable section
open Filter Topology Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum TensorProjection

variable {G B : Type} [Group G] [MeasurableSpace G] [MeasurableMul G]
    [TopologicalSpace G] [ContinuousInv G] [CompactSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    [Fintype B] (ρ : G → State B ≃L[ℝ] State B)
    (mul : ∀ g h x, ρ g (ρ h x) = ρ (g * h) x)
    (orbit : ∀ x, Continuous fun g => ρ g x)
    (R : G →* Tensor) (rot : ∀ g, R g ∈ SO)
    (onto : ∀ r ∈ SO, ∃ g, R g = r)
    (geom : ∀ g x, metric (ρ g x) = rotateMetric (R g) (metric x))


variable [MeasurableInv G] [IsInvInvariant μ] [DecidableEq B] {d : ℕ}

include mul onto in
/-- Both retained spin charts are constructed from the same regulated
actions and the same stability test on the unshifted bath. No spin
basis, spinwise positivity or canonical complement is supplied. -/
theorem spin_reduction (D : Energy B d) (x : State B) (F : Flux B d)
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (bg : ∀ g, ρ g x = x)
    (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)
    (inv : ∀ g y v, action D F (cell 1) a b (fun t _ => ρ g (y + t • v)) =
      action D F (cell 1) a b (fun t _ => y + t • v))
    (T : State B →ₗ[ℝ] State B) (tx : T x = x) (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ g y, T (ρ g y) = ρ g (T y))
    (rev : ∀ y v, action D F (cell 1) a b (fun t _ => T (y + (a + b - t) • v)) =
      action D F (cell 1) a b (fun t _ => y + t • v))
    (p6 : ∀ u, deriv (fun r : ℝ => action D F (cell 1) a b
      (fun _ _ => x + r • gravity B u)) 0 = 0)
    (p8 : ∀ q p : B → ℝ, q ≠ 0 ∨ p ≠ 0 → ∀ π,
      Fixed (homogeneous D) x (gravity B).toContinuousLinearMap (state 0 0 0 q p) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D F (cell V) (fun _ => x + r • state 0 0 0 q p + gravity B (π r)))) 0)
          atTop (𝓝 c))
    (p0 : IsUnit (spinBlock D x spinZero).det) (p2 : IsUnit (spinBlock D x spinTwo).det) :
    Realized (homogeneous D) x T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
    Realized (homogeneous D) x T (tensorPart μ ρ orbit R rot geom) (cartesian.read.comp spinTwo) := by
  have hs : volume.real (cell 1) ≠ 0 := by rw [vol 1 one_pos]; exact one_ne_zero
  let Z := spinFrames μ ρ mul orbit R rot onto geom D F (cell 1) ab hs x bg inv l
  have p9 : Z.P9 :=
    (spinFrames_P9 μ ρ mul orbit R rot onto geom D F (cell 1) ab hs x bg inv l).mpr ⟨p0,p2⟩
  have sym := time_affine D F (cell 1) a b T hs rev
  have rest := rest_of_action D F (cell 1) a b x ab hs p6
  have int := orbit_integrable μ ρ orbit
  let S := (scalarMap μ ρ orbit).toLinearMap
  let P := (tensorPart μ ρ orbit R rot geom).toLinearMap
  let M := (metricMap B).comp (S.comp (geometry B))
  have trace (y) : metric (S y) =
      cartesian.read (spinZero (fun _ => (cartesian.write (metric y)).trace / 3)) := by
    have e := (scalar_metric μ ρ mul int R rot onto geom y).1
    have h := congrArg cartesian.read e
    rw [cartesian.right] at h
    exact h
  have sm (y) : metric (S y) = M (metric y) := by
    change metric (S y) = metric (S (geometry B (metric y)))
    rw [trace, trace]
    rfl
  have sg (u) : S (gravity B u) = gravity B (M u) := by
    change S (gravity B u) = gravity B (metric (S (geometry B u)))
    rw [trace]
    exact (scalar_momentum μ ρ mul int R rot onto geom D F (cell 1) ab hs l inv u).1
  let N : Metric →ₗ[ℝ] Metric := LinearMap.id - M
  have pm (y) : metric (P y) = N (metric y) := by
    have e : metric (P y) = metric y - metric (S y) :=
      tensor_metric μ ρ mul orbit R rot onto geom y
    rw [e, sm]; rfl
  have pg (u) : P (gravity B u) = gravity B (N u) := by
    have e : P (gravity B u) = gravity B u - S (gravity B u) :=
      tensor_momentum μ ρ mul orbit R rot onto geom D F (cell 1) ab hs l inv u
    rw [e, sg, ← map_sub]; rfl
  have th (g y z) : theta B (ρ g y) (ρ g z) = theta B y z := by
    have h := (rotation_affine D F (cell 1) a b (ρ g).toLinearEquiv.toLinearMap hs
      (inv g)).signed ab (homogeneous_smooth D).continuous y z
    rw [one_mul] at h
    exact h
  have sa (y z) : theta B (S y) z = theta B y (S z) :=
    (scalar_cross μ ρ mul int (theta B) th y z).trans
      (scalar_cross μ ρ mul int (theta B).flip (fun g u v => th g v u) z y).symm
  have pa := tensor_theta μ ρ mul orbit R rot geom D F (cell 1) ab hs inv
  have sl (χ : G → ℝ) (hi : ∀ y, Integrable (fun g => χ g • ρ g y) μ)
      (y) (hy : lapseShift y = 0) : lapseShift (project μ (fun g z => ρ g z) χ y) = 0 := by
    let A : State B →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := lapseShift, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change A.toContinuousLinearMap (∫ g, χ g • ρ g y ∂μ) = 0
    rw [← A.toContinuousLinearMap.integral_comp_comm (hi y)]
    have e (g) : A (ρ g y) = 0 := l g y hy
    simp [e]
  have z0 : (Z.spin false).proj = ⇑S := by
    funext y
    change (∫ g, (1 : ℝ) • ρ g y ∂μ) = ∫ g, ρ g y ∂μ
    simp
  have z2 : (Z.spin true).proj = ⇑P := rfl
  have cs (y) : T (S y) = S (T y) := by
    rw [← z0]
    exact project_commutes μ (fun g z => ρ g z) (fun _ => 1) T.toContinuousLinearMap comm y
      ((Z.spin false).integrable y)
  have cp (y) : T (P y) = P (T y) :=
    project_commutes μ (fun g z => ρ g z) (weight R) T.toContinuousLinearMap comm y
      ((Z.spin true).integrable y)
  have ls (y) (hy : lapseShift y = 0) : lapseShift (S y) = 0 := by
    rw [← z0]
    exact sl (fun _ => 1) (Z.spin false).integrable y hy
  have lp (y) (hy : lapseShift y = 0) : lapseShift (P y) = 0 :=
    sl (weight R) (Z.spin true).integrable y hy
  constructor
  · have h := reduction_of_projection S M (scalar_twice μ ρ mul orbit) sa ls sm T sq tl tm cs
      D x Z false (cartesian.read.comp spinZero) (congrFun z0) rfl sg
      F cell vol ab tx sym rest p8 p9
    rw [z0] at h
    exact h
  · have h := reduction_of_projection P N
      (tensor_twice μ ρ mul orbit R rot onto geom) pa lp pm T sq tl tm cp
      D x Z true (cartesian.read.comp spinTwo) (congrFun z2) rfl pg
      F cell vol ab tx sym rest p8 p9
    exact h

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
