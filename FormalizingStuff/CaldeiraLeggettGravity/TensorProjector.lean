module

public import FormalizingStuff.CaldeiraLeggettGravity.TensorSpin
public import FormalizingStuff.CaldeiraLeggettGravity.Symmetry
import Mathlib.Tactic.Linarith

/-! # The spin-two Haar projection on a real homogeneous state space

Average rank-one maps from the trace-free metric representation. The
resulting maps intertwine rotations. Their traces fix the normalization
without any assumption about the spin content of the environment. -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.TensorProjection
open FourierStability SpatialMomentum

variable {G E : Type} [Group G] (R : G →* Tensor)

abbrev U (g : G) := tensorAction (R g)

def weight (g : G) : ℝ := 5 * tensorTrace (R g⁻¹)

variable (rot : ∀ g, R g ∈ SO)
include rot in
theorem weight_inv (g : G) : weight R g⁻¹ = weight R g := by
  have orth := (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp (rot g)).1
  have e : R g⁻¹ = (R g)ᵀ := by
    calc R g⁻¹ = R g⁻¹ * (R g * (R g)ᵀ) := by rw [orth, Matrix.mul_one]
         _ = _ := by rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  rw [weight, weight, inv_inv, e, tensorTrace_transpose]

include rot in
theorem act_mul (g h : G) (v : Quintet) : U R g (U R h v) = U R (g * h) v := by
  rw [U, U, U, tensorAction_mul _ (rot h), map_mul]

variable [MeasurableSpace G] [TopologicalSpace G] [ContinuousInv G] [CompactSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (cont : ∀ v, Continuous fun g => U R g v)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : G → E →ₗ[ℝ] E) (orbit : ∀ x, Continuous fun g => ρ g x)

include cont in
omit [MeasurableSpace G] [CompactSpace G] [OpensMeasurableSpace G] in
theorem weight_continuous : Continuous (weight R) := by
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).comp ((cont (Pi.single i 1)).comp continuous_inv)

include cont orbit in
omit [FiniteDimensional ℝ E] in
theorem weight_integrable (x : E) : Integrable (fun g => weight R g • ρ g x) μ :=
  ((weight_continuous R cont).smul (orbit x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include cont orbit in
omit [FiniteDimensional ℝ E] in
theorem entry_integrable (i : Fin 5) (x : E) (v : Quintet) :
    Integrable (fun g => U R g⁻¹ v i • ρ g x) μ :=
  (((continuous_apply i).comp ((cont v).comp continuous_inv)).smul
    (orbit x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def entry (i : Fin 5) (x : E) : Quintet →ₗ[ℝ] E where
  toFun v := ∫ g, U R g⁻¹ v i • ρ g x ∂μ
  map_add' := by
    intro v w
    simp only [map_add, Pi.add_apply, add_smul]
    exact integral_add (entry_integrable R μ cont ρ orbit i x v)
      (entry_integrable R μ cont ρ orbit i x w)
  map_smul' := by
    intro a v
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, integral_smul]

variable [MeasurableMul G] [IsMulLeftInvariant μ]
    (mul : ∀ g h x, ρ g (ρ h x) = ρ (g * h) x)

include rot mul in
theorem intertwines (i : Fin 5) (x : E) (h : G) (v : Quintet) :
    entry R μ cont ρ orbit i x (U R h v) = ρ h (entry R μ cont ρ orbit i x v) := by
  change (∫ g, U R g⁻¹ (U R h v) i • ρ g x ∂μ) =
    (ρ h).toContinuousLinearMap (∫ g, U R g⁻¹ v i • ρ g x ∂μ)
  rw [← (ρ h).toContinuousLinearMap.integral_comp_comm (entry_integrable R μ cont ρ orbit i x v),
    ← integral_mul_left_eq_self (μ := μ) (fun g => U R g⁻¹ (U R h v) i • ρ g x) h]
  simp only [act_mul R rot, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, map_smul,
    LinearMap.coe_toContinuousLinearMap', mul]

private theorem row (A : Quintet →ₗ[ℝ] Quintet) (v : Quintet) (i : Fin 5) :
    (∑ j, A (Pi.single j 1) i * v j) = A v i := by
  have e : ∑ j, v j • (Pi.single j (1 : ℝ) : Quintet) = v := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [← e]
  simp only [_root_.map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

omit [MeasurableMul G] [IsMulLeftInvariant μ] in
include rot in
private theorem entry_trace (i : Fin 5) (x : Quintet) :
    (∑ j, entry R μ cont (U R) cont i x (Pi.single j 1) j) = x i := by
  let f := fun (j : Fin 5) (g : G) => U R g⁻¹ (Pi.single j 1) i • U R g x
  have int (j) : Integrable (f j) μ := entry_integrable R μ cont (U R) cont i x _
  let p := fun j => (ContinuousLinearMap.proj j : Quintet →L[ℝ] ℝ)
  have he (j) : entry R μ cont (U R) cont i x (Pi.single j 1) j =
      ∫ g, p j (f j g) ∂μ := ((p j).integral_comp_comm (int j)).symm
  have diag (g) : ∑ j, p j (f j g) = x i := by
    change (∑ j, U R g⁻¹ (Pi.single j 1) i * U R g x j) = x i
    rw [row, act_mul R rot, inv_mul_cancel, U, map_one, tensorAction_one]
  simp_rw [he]
  rw [← integral_finsetSum _ (fun j _ => (p j).integrable_comp (int j))]
  simp [diag]

variable (onto : ∀ r ∈ SO, ∃ g, R g = r)

include rot onto in
theorem entry_tensor (i : Fin 5) (x v : Quintet) :
    entry R μ cont (U R) cont i x v = (x i / 5) • v := by
  let L := entry R μ cont (U R) cont i x
  have comm (r) (hr : r ∈ SO) (w) : L (tensorAction r w) = tensorAction r (L w) := by
    obtain ⟨g,rfl⟩ := onto r hr
    exact intertwines R rot μ cont (U R) cont (act_mul R rot) i x g w
  obtain ⟨c,hc⟩ := tensor_schur L comm
  have e : (∑ j, L (Pi.single j 1) j) = x i := entry_trace R rot μ cont i x
  simp [hc] at e
  rw [hc, show c = x i / 5 by linarith]

omit [MeasurableMul G] [IsMulLeftInvariant μ] [FiniteDimensional ℝ E] in
theorem expand (x : E) :
    project μ (fun g y => ρ g y) (weight R) x =
      (5 : ℝ) • ∑ i, entry R μ cont ρ orbit i x (Pi.single i 1) := by
  unfold project
  have e (g) : weight R g • ρ g x =
      (5 : ℝ) • ∑ i, U R g⁻¹ (Pi.single i 1) i • ρ g x := by
    rw [weight, tensorTrace, mul_smul, Finset.sum_smul]
  simp_rw [e]
  rw [integral_smul, integral_finsetSum _ (fun i _ =>
    entry_integrable R μ cont ρ orbit i x (Pi.single i 1))]
  rfl

include rot onto cont in
theorem fixes_tensor (v : Quintet) :
    project μ (fun g y => U R g y) (weight R) v = v := by
  rw [expand R μ cont (U R) cont]
  ext k
  simp [entry_tensor R rot μ cont onto, Finset.sum_apply, Pi.single_apply]
  ring

omit [MeasurableMul G] [IsMulLeftInvariant μ] in
include cont orbit in
theorem natural {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (σ : G → F →ₗ[ℝ] F) (L : E →ₗ[ℝ] F) (comm : ∀ g x, L (ρ g x) = σ g (L x)) (x : E) :
    L (project μ (fun g y => ρ g y) (weight R) x) =
      project μ (fun g y => σ g y) (weight R) (L x) := by
  change L.toContinuousLinearMap (∫ g, weight R g • ρ g x ∂μ) = _
  rw [← L.toContinuousLinearMap.integral_comp_comm (weight_integrable R μ cont ρ orbit x)]
  simp only [LinearMap.coe_toContinuousLinearMap', map_smul, comm, project]

include rot onto cont in
theorem fixes (L : Quintet →ₗ[ℝ] E) (comm : ∀ g v, L (U R g v) = ρ g (L v)) (v : Quintet) :
    project μ (fun g y => ρ g y) (weight R) (L v) = L v := by
  rw [← natural R μ cont (U R) cont ρ L comm, fixes_tensor R rot μ cont onto]

/-- The character projector as a continuous linear map, for projection of histories. -/
def part : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := project μ (fun g y => ρ g y) (weight R)
    map_add' := by
      intro x y
      simp only [project, map_add, smul_add]
      exact integral_add (weight_integrable R μ cont ρ orbit x)
        (weight_integrable R μ cont ρ orbit y)
    map_smul' := by
      intro a x
      simp only [project, map_smul, RingHom.id_apply, smul_comm _ a, integral_smul] }

include rot onto mul in
theorem idempotent (x : E) :
    part R μ cont ρ orbit (part R μ cont ρ orbit x) = part R μ cont ρ orbit x := by
  let P := part R μ cont ρ orbit
  have e : P x = (5 : ℝ) • ∑ i, entry R μ cont ρ orbit i x (Pi.single i 1) :=
    expand R μ cont ρ orbit x
  have fixed (i) (v) : P (entry R μ cont ρ orbit i x v) = entry R μ cont ρ orbit i x v :=
    fixes R rot μ cont ρ onto _ (intertwines R rot μ cont ρ orbit mul i x) v
  change P (P x) = P x
  rw [e, map_smul, _root_.map_sum]
  simp only [fixed]

end FormalizingStuff.CaldeiraLeggettGravity.TensorProjection
