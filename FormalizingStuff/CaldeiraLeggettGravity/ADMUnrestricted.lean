module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMSpinReduction
public import FormalizingStuff.CaldeiraLeggettGravity.ADMTranslations

/-! # Homogeneous action before fixing lapse and shift -/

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


variable [MeasurableInv G] [IsInvInvariant μ] {d : ℕ}

private def stripLinear (B : Type) : State B →ₗ[ℝ] State B where
  toFun := strip
  map_add' := by
    intro x y
    funext i
    rcases i with i|i <;> simp [strip]
  map_smul' := by
    intro a x
    funext i
    rcases i with i|i <;> simp [strip]

/-- Three projected histories on the canonical slice. The residual
has zero metric and neither of the retained spin components. -/
def BulkDecomposition (D : Energy B d) (x : State B) (S P : State B →L[ℝ] State B) : Prop :=
  let L := fun u v => theta B u v - hessian (homogeneous D) x u u / 2
  let A := fun u => S (strip u)
  let C := fun u => P (strip u)
  let W := fun u => strip u - A u - C u
  (∀ u, lapseShift (A u) = 0 ∧ S (A u) = A u ∧
    lapseShift (C u) = 0 ∧ P (C u) = C u ∧
    lapseShift (W u) = 0 ∧ metric (W u) = 0 ∧ S (W u) = 0 ∧ P (W u) = 0) ∧
  (∀ u v, L u v = L (A u) (A v) + L (C u) (C v) + L (W u) (W v)) ∧
  (∀ (y : ℝ → State B) t, DifferentiableAt ℝ y t →
    HasDerivAt (fun r => A (y r)) (A (deriv y t)) t ∧
    HasDerivAt (fun r => C (y r)) (C (deriv y t)) t ∧
    HasDerivAt (fun r => W (y r)) (W (deriv y t)) t)

include mul onto in
theorem bulk_decomposition (D : Energy B d) (x : State B) (F : Flux B d)
    (s : Set Wave) {a b : ℝ} (ab : a < b) (hs : volume.real s ≠ 0)
    (bg : ∀ g, ρ g x = x) (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)
    (inv : ∀ g y v, action D F s a b (fun t _ => ρ g (y + t • v)) =
      action D F s a b (fun t _ => y + t • v))
    (drop : ∀ u v, theta B u v - hessian (homogeneous D) x u u / 2 =
      theta B (strip u) (strip v) - hessian (homogeneous D) x (strip u) (strip u) / 2) :
    BulkDecomposition D x (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) := by
  let S := scalarMap μ ρ orbit
  let P := tensorPart μ ρ orbit R rot geom
  have si (u) : S (S u) = S u := scalar_twice μ ρ mul orbit u
  have pi (u) : P (P u) = P u := tensor_twice μ ρ mul orbit R rot onto geom u
  have sp (u) : S (P u) = 0 := scalar_tensor μ ρ mul orbit R rot onto geom u
  have ps (u) : P (S u) = 0 := tensor_scalar μ ρ mul orbit R rot onto geom u
  have sl (χ : G → ℝ) (u) (hi : Integrable (fun g => χ g • ρ g (strip u)) μ) :
      lapseShift (project μ (fun g z => ρ g z) χ (strip u)) = 0 := by
    let A : State B →ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := lapseShift, map_add' := by intros; rfl, map_smul' := by intros; rfl }
    change A.toContinuousLinearMap (∫ g, χ g • ρ g (strip u) ∂μ) = 0
    rw [← A.toContinuousLinearMap.integral_comp_comm hi]
    have e (g) : A (ρ g (strip u)) = 0 := l g _ (strip_zero _)
    simp [e]
  refine ⟨?_, fun u v => (drop u v).trans
    (split_spins μ ρ mul orbit R rot onto geom D F s ab hs x bg inv _ _), ?_⟩
  · intro u
    have sa : lapseShift (S (strip u)) = 0 := by
      have e := sl (fun _ => 1) u (by simpa using orbit_integrable μ ρ orbit (strip u))
      simp only [project, one_smul] at e
      exact e
    have pa : lapseShift (P (strip u)) = 0 :=
      sl (weight R) u (weight_integrable R μ (tensor_continuous ρ orbit R rot geom)
        (linearAction ρ) orbit _)
    refine ⟨sa, si _, pa, pi _, ?_, ?_, ?_, ?_⟩
    · change lapseShift (strip u) - lapseShift (S (strip u)) - lapseShift (P (strip u)) = 0
      rw [strip_zero, sa, pa, sub_zero, sub_zero]
    · change metric (strip u - S (strip u)) - metric (P (strip u)) = 0
      exact sub_eq_zero.mpr (tensor_metric μ ρ mul orbit R rot onto geom (strip u)).symm
    · change S (strip u - S (strip u) - P (strip u)) = 0
      rw [map_sub, map_sub, si, sp, sub_self, sub_zero]
    · change P (strip u - S (strip u) - P (strip u)) = 0
      rw [map_sub, map_sub, pi, ps, sub_zero, sub_self]
  · intro y t dy
    have h : HasDerivAt (fun r => strip (y r)) (strip (deriv y t)) t :=
      (stripLinear B).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t dy.hasDerivAt
    have k := project_history μ ρ orbit R rot geom _ h.differentiableAt
    rw [h.deriv] at k
    exact k

variable [DecidableEq B] (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i)) (q p : B → ℝ)

local notation "D₀" => density H smooth
local notation "x₀" => background q p

include mul onto in
/-- Start with arbitrary multiplier variations. The canonical background
equation also supplies the pure momentum test. The two forms of the
spatial translation hypothesis are alternatives. -/
theorem unrestricted_reduction (F : Flux B d)
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (bg : ∀ g, ρ g x₀ = x₀)
    (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)
    (inv : ∀ g y v, action D₀ F (cell 1) a b (fun t _ => ρ g (y + t • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (T : State B →ₗ[ℝ] State B) (tx : T x₀ = x₀) (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
    (comm : ∀ g y, T (ρ g y) = ρ g (T y))
    (rev : ∀ y v, action D₀ F (cell 1) a b (fun t _ => T (y + (a + b - t) • v)) =
      action D₀ F (cell 1) a b (fun t _ => y + t • v))
    (rest : ∀ u, fderiv ℝ (homogeneous D₀) x₀ (strip u) = 0)
    (translations :
      (∀ (i : Fin 3) u, let v := translation i (fun _ => x₀) 0
        euler (H i.succ) (fun _ => x₀) 0 u = theta B u v - theta B v u) ∨
      (∀ (i : Fin 3) (u : State B), ∀ᶠ r : ℝ in 𝓝 0,
        action D₀ F (cell 1) a b (fun _ _ => withL (unitL + Pi.single i.succ 1) (x₀ + r • u)) =
        action D₀ F (cell 1) a b (fun _ _ => withL unitL (x₀ + r • u))))
    (p8 : ∀ u v : B → ℝ, u ≠ 0 ∨ v ≠ 0 → ∀ π,
      Fixed (homogeneous D₀) x₀ (gravity B).toContinuousLinearMap (state 0 0 0 u v) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D₀ F (cell V) (fun _ => x₀ + r • state 0 0 0 u v + gravity B (π r)))) 0)
          atTop (𝓝 c))
    (p0 : IsUnit (spinBlock D₀ x₀ spinZero).det) (p2 : IsUnit (spinBlock D₀ x₀ spinTwo).det) :
    BulkDecomposition D₀ x₀ (scalarMap μ ρ orbit) (tensorPart μ ρ orbit R rot geom) ∧
    Realized (homogeneous D₀) x₀ T (scalarMap μ ρ orbit) (cartesian.read.comp spinZero) ∧
    Realized (homogeneous D₀) x₀ T (tensorPart μ ρ orbit R rot geom) (cartesian.read.comp spinTwo) := by
  have hs : volume.real (cell 1) ≠ 0 := by rw [vol 1 one_pos]; exact one_ne_zero
  constructor
  · apply bulk_decomposition μ ρ mul orbit R rot onto geom D₀ x₀ F (cell 1) ab hs bg l inv
    rcases translations with gen | pull
    · exact drop_multipliers H smooth q p (lapse_from_background H smooth q p rest) gen
    · exact eliminate H smooth q p F (cell 1) ab hs rest pull
  · apply spin_reduction μ ρ mul orbit R rot onto geom D₀ x₀ F cell vol ab bg l inv
      T tx sq tl tm comm rev _ p8 p0 p2
    intro u
    let f := fun r : ℝ => x₀ + r • gravity B u
    have hf : HasDerivAt f (gravity B u) 0 := by
      simpa [f] using (((hasDerivAt_id' (0 : ℝ)).smul_const (gravity B u)).const_add x₀)
    have hd := (((homogeneous_smooth D₀).differentiable (by norm_num)) x₀).hasFDerivAt
    have dt := hd.comp_hasDerivAt_of_eq 0 hf (by simp [f])
    have e : fderiv ℝ (homogeneous D₀) x₀ (gravity B u) = 0 := by
      have h := rest (gravity B u)
      have he : strip (gravity B u) = gravity B u := by
        funext i
        rcases i with i|i <;> rfl
      rwa [he] at h
    simp only [static_action, ← mul_assoc]
    have eq := (dt.neg.const_mul (volume.real (cell 1) * (b - a))).deriv
    rw [e, neg_zero, mul_zero] at eq
    exact eq

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
