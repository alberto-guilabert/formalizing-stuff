module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMProjectors
import Mathlib.Tactic.Ring

/-! # The two retained homogeneous momentum frames and the residual action -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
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


include mul in
omit [MeasurableSpace G] [MeasurableMul G] [TopologicalSpace G] [ContinuousInv G]
  [CompactSpace G] [OpensMeasurableSpace G] [Fintype B] in
theorem inverse_rotation (g : G) : (ρ g).symm = ρ g⁻¹ := by
  have one (x) : ρ 1 x = x := (ρ 1).injective (by rw [mul, one_mul])
  apply ContinuousLinearEquiv.ext
  funext x
  apply (ρ g).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, mul, mul_inv_cancel, one]

variable {d : ℕ} (D : Energy B d) (F : Flux B d) (s : Set Wave)
    {a b : ℝ} (ab : a < b) (hs : volume.real s ≠ 0)
    (x : State B) (bg : ∀ g, ρ g x = x)
    (inv : ∀ g y v, action D F s a b (fun t _ => ρ g (y + t • v)) =
      action D F s a b (fun t _ => y + t • v))

include ab hs bg inv in
omit [Group G] [MeasurableSpace G] [MeasurableMul G] [TopologicalSpace G]
  [ContinuousInv G] [CompactSpace G] [OpensMeasurableSpace G] in
theorem static_rotation (g : G) (y : State B) (r : ℝ) :
    homogeneous D (x + r • ρ g y) = homogeneous D (x + r • y) := by
  have sym := rotation_affine D F s a b (ρ g).toLinearEquiv.toLinearMap hs (inv g)
  have e : homogeneous D (ρ g (x + r • y)) = homogeneous D (x + r • y) := sym.static ab _
  rwa [map_add, map_smul, bg] at e

def scalarSpin : Spin μ (homogeneous D) x where
  ρ := ρ
  inverse := inverse_rotation ρ mul
  χ _ := 1
  real_char _ := rfl
  integrable y := by simpa only [one_smul] using orbit_integrable μ ρ orbit y
  invariant g y := Filter.Eventually.of_forall (static_rotation ρ D F s ab hs x bg inv g y)

def tensorSpin : Spin μ (homogeneous D) x where
  ρ := ρ
  inverse := inverse_rotation ρ mul
  χ := weight R
  real_char := weight_inv R rot
  integrable := weight_integrable R μ (tensor_continuous ρ orbit R rot geom) (linearAction ρ) orbit
  invariant g y := Filter.Eventually.of_forall (static_rotation ρ D F s ab hs x bg inv g y)

abbrev axes : Bool → Type
  | false => Fin 1
  | true => Fin 5

def columns : (i : Bool) → (axes i → ℝ) →ₗ[ℝ] Tensor
  | false => spinZero
  | true => spinTwo

variable (l : ∀ g y, lapseShift y = 0 → lapseShift (ρ g y) = 0)

/-- Realize both indices of the homogeneous reduction theorem with the
original Cartesian momentum columns. No bath basis is chosen here. -/
def spinFrames : MomentumFrames μ (homogeneous D) x (gravity B) := by
  let S := scalarMap μ ρ orbit
  let P := tensorPart μ ρ orbit R rot geom
  let A := scalarSpin μ ρ mul orbit D F s ab hs x bg inv
  let C := tensorSpin μ ρ mul orbit R rot geom D F s ab hs x bg inv
  have ha (y) : A.proj y = S y := by
    change (∫ g, (1 : ℝ) • ρ g y ∂μ) = ∫ g, ρ g y ∂μ
    simp
  have hc (y) : C.proj y = P y := rfl
  have he (u) : P (gravity B u) = gravity B u - S (gravity B u) :=
    tensor_momentum μ ρ mul orbit R rot onto geom D F s ab hs l inv u
  have h (u) := scalar_momentum μ ρ mul (orbit_integrable μ ρ orbit) R rot onto geom
    D F s ab hs l inv u
  have h0 (u) : S (gravity B u) = gravity B
      (cartesian.read (spinZero (fun _ => (cartesian.write u).trace / 3))) := (h u).1
  refine {
    I := Bool
    C := axes
    finite := by intro i; cases i <;> unfold axes <;> infer_instance
    dec := by intro i; cases i <;> unfold axes <;> infer_instance
    spin := fun i => if i then C else A
    J := fun i => (gravity B).comp (cartesian.read.comp (columns i))
    all := ?_
    inside := ?_
    span := ?_
    includeπ := fun i v => ⟨cartesian.read (columns i v), rfl⟩ }
  · intro u zero
    have e : A.proj (gravity B u) = 0 := zero false
    have f : C.proj (gravity B u) = 0 := zero true
    rw [ha] at e
    rw [hc, he, e, sub_zero] at f
    exact congrArg momentum f
  · intro i v
    cases i
    · change A.proj (gravity B (cartesian.read (spinZero v))) = _
      rw [ha, h0, cartesian.left _ (by simp [spinZero])]
      have eq : (fun _ : Fin 1 => (spinZero v).trace / 3) = v := by
        funext i
        rw [Subsingleton.elim i 0]
        simp [spinZero, trace_smul, trace_one]
      rw [eq]
      rfl
    · change C.proj (gravity B (cartesian.read (spinTwo v))) = _
      obtain ⟨sym,tr⟩ := (spinTwo_range _).mp ⟨v,rfl⟩
      rw [hc, he, h0, cartesian.left _ sym, tr]
      simp only [zero_div, show (fun _ : Fin 1 => (0 : ℝ)) = 0 from rfl, map_zero, sub_zero]
      rfl
  · intro i u
    cases i
    · exact ⟨_, (ha _).trans (h0 u)⟩
    · obtain ⟨v,hv⟩ := (h u).2
      exact ⟨v, (hc _).trans ((he _).trans hv)⟩

theorem spinFrames_P9 :
    (spinFrames μ ρ mul orbit R rot onto geom D F s ab hs x bg inv l).P9 ↔
      IsUnit (spinBlock D x spinZero).det ∧ IsUnit (spinBlock D x spinTwo).det := by
  constructor
  · intro h
    exact ⟨h false, h true⟩
  · rintro ⟨h0,h2⟩ i
    change Bool at i
    cases i
    · exact h0
    · exact h2

variable [MeasurableInv G] [IsInvInvariant μ]

include mul ab hs inv in
omit [MeasurableMul G] [IsMulLeftInvariant μ] in
theorem tensor_theta (u v : State B) :
    theta B (tensorPart μ ρ orbit R rot geom u) v =
      theta B u (tensorPart μ ρ orbit R rot geom v) := by
  let Q : State B →L[ℝ] State B →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (theta B)).toContinuousLinearMap
  have act (g y z) : Q (ρ g y) z = Q y (ρ g⁻¹ z) := by
    have sym := rotation_affine D F s a b (ρ g).toLinearEquiv.toLinearMap hs (inv g)
    have h : 1 * theta B (ρ g y) (ρ g (ρ g⁻¹ z)) = theta B y (ρ g⁻¹ z) :=
      sym.signed ab (homogeneous_smooth D).continuous y (ρ g⁻¹ z)
    rw [one_mul, ← inverse_rotation ρ mul g, ContinuousLinearEquiv.apply_symm_apply,
      inverse_rotation ρ mul g] at h
    exact h
  exact project_adjoint μ (fun g y => ρ g y) (weight R) Q act (weight_inv R rot)
    (weight_integrable R μ (tensor_continuous ρ orbit R rot geom) (linearAction ρ) orbit) u v

omit [Fintype B] in
private theorem separate_pair (Q : State B →L[ℝ] State B →L[ℝ] ℝ)
    (P : State B →L[ℝ] State B) (idem : ∀ u, P (P u) = P u)
    (adj : ∀ u v, Q (P u) v = Q u (P v)) (u v : State B) :
    Q u v = Q (P u) (P v) + Q (u - P u) (v - P v) := by
  simp only [map_sub, _root_.sub_apply, adj, idem]
  ring

include mul onto ab hs bg inv in
/-- The actual quadratic bulk splits into scalar, spin-two and remaining
environmental terms. The last term has no metric coordinate. -/
theorem split_spins (u v : State B) :
    let S := scalarMap μ ρ orbit
    let P := tensorPart μ ρ orbit R rot geom
    let L := fun y w => theta B y w - hessian (homogeneous D) x y y / 2
    L u v = L (S u) (S v) + L (P u) (P v) + L (u - S u - P u) (v - S v - P v) := by
  intro S P L
  have pidem := tensor_twice μ ρ mul orbit R rot onto geom
  have he (y) : P (y - S y) = P y := by
    rw [map_sub, show P (S y) = 0 from tensor_scalar μ ρ mul orbit R rot onto geom y, sub_zero]
  let Q : State B →L[ℝ] State B →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (theta B)).toContinuousLinearMap
  have hq : ∀ y w, Q (P y) w = Q y (P w) :=
    tensor_theta μ ρ mul orbit R rot geom D F s ab hs inv
  let H := hessian (homogeneous D) x
  have hh : ∀ y w, H (P y) w = H y (P w) :=
    (tensorSpin μ ρ mul orbit R rot geom D F s ab hs x bg inv).adjoint
      (homogeneous_smooth D).contDiffAt
  have qt := separate_pair Q P pidem hq (u - S u) (v - S v)
  have ht := separate_pair H P pidem hh (u - S u) (u - S u)
  rw [he, he] at qt
  rw [he] at ht
  have h : L u v = L (S u) (S v) + L (u - S u) (v - S v) :=
    split_bulk μ ρ mul (orbit_integrable μ ρ orbit) D F s ab hs x bg inv u v
  rw [h]
  change Q (S u) (S v) - H (S u) (S u) / 2 +
    (Q (u - S u) (v - S v) - H (u - S u) (u - S u) / 2) =
    Q (S u) (S v) - H (S u) (S u) / 2 + (Q (P u) (P v) - H (P u) (P u) / 2) +
      (Q (u - S u - P u) (v - S v - P v) - H (u - S u - P u) (u - S u - P u) / 2)
  rw [qt, ht]
  ring

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
