module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMGeometricAction
import Mathlib.Tactic.Linarith

/-! # Fixed geometry and corrected kinetic coefficients

The energy in the physical tests is (12). The zero velocity test varies
all six metric momenta. For (26) one branch per environmental direction
suffices. For (87) allow arbitrary invertible momentum coordinates.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum

variable {B : Type} [Fintype B] {d : ℕ} (D : Energy B d) (F : Flux B d)
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V) (x : State B)

def cellEnergy (V : ℝ) (w : State B) := hamiltonian D F (cell V) (fun _ => w)

include vol in
theorem cellEnergy_first (V : ℝ) (hv : 0 < V) (w u : State B) :
    deriv (fun s : ℝ => cellEnergy D F cell V (w + s • u)) 0 =
      V * fderiv ℝ (homogeneous D) w u := by
  have line : HasDerivAt (fun s : ℝ => w + s • u) u 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add w)
  have he := ((homogeneous_smooth D).differentiable (by norm_num) w).hasFDerivAt
  simp only [cellEnergy, hamiltonian_constant, vol V hv]
  exact ((he.comp_hasDerivAt_of_eq 0 line (by simp)).const_mul V).deriv

/-- (24) with the momentum determined by vanishing metric velocity.
The environmental direction has no metric or multiplier components. -/
def RestBranch (z : B ⊕ B → ℝ) (π : ℝ → Metric) : Prop :=
  π 0 = 0 ∧ ContDiffAt ℝ 1 π 0 ∧ ∀ᶠ r in 𝓝 (0 : ℝ), ∀ V > 0, ∀ w : Metric,
    deriv (fun s : ℝ => cellEnergy D F cell V
      (x + r • bath z + gravity B (π r) + s • gravity B w)) 0 = 0

include vol in
theorem restBranch_iff (z : B ⊕ B → ℝ) (π : ℝ → Metric) :
    RestBranch D F cell x z π ↔
      Fixed (homogeneous D) x (gravity B).toContinuousLinearMap (bath z) π := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro test
    filter_upwards [test] with r hr
    intro w
    simpa only [cellEnergy_first D F cell vol 1 one_pos, one_mul] using! hr 1 one_pos w
  · intro test
    filter_upwards [test] with r hr
    intro V hv w
    rw [cellEnergy_first D F cell vol V hv, show fderiv ℝ (homogeneous D)
      (x + r • bath z + gravity B (π r)) (gravity B w) = 0 from hr w, mul_zero]

def rayEnergy (z : B ⊕ B → ℝ) (π : ℝ → Metric) (V r : ℝ) :=
  cellEnergy D F cell V (x + r • bath z + gravity B (π r))

/-- The homogeneous part of (26) on one physical branch per nonzero ray. -/
def StableRays : Prop :=
  ∀ z : B ⊕ B → ℝ, z ≠ 0 → ∃ π, RestBranch D F cell x z π ∧
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ *
      deriv (deriv (rayEnergy D F cell x z π V)) 0) atTop (𝓝 c)

include vol in
theorem branch_independence (z : B ⊕ B → ℝ) {π σ : ℝ → Metric}
    (p : RestBranch D F cell x z π) (s : RestBranch D F cell x z σ) (V : ℝ) (hv : 0 < V) :
    V⁻¹ * deriv (deriv (rayEnergy D F cell x z π V)) 0 =
      V⁻¹ * deriv (deriv (rayEnergy D F cell x z σ V)) 0 := by
  have hp := (restBranch_iff D F cell vol x z π).mp p
  have hs := (restBranch_iff D F cell vol x z σ).mp s
  let A := (gravity B).toContinuousLinearMap
  have hd : HasDerivAt (fun r : ℝ => x + r • bath z + A (π r)) (bath z + A (deriv π 0)) 0 := by
    simpa [Function.comp_def] using! (((hasDerivAt_id' (0 : ℝ)).smul_const (bath z)).const_add x).add
      (A.hasFDerivAt.comp_hasDerivAt 0 (hp.2.1.differentiableAt one_ne_zero).hasDerivAt)
  have sm := (homogeneous_smooth D).contDiffAt (x := x)
  have crit (u) := velocity_tangent sm (by simp [hp.1]) hd (A u) (hp.2.2.mono fun _ hr => hr u)
  unfold rayEnergy cellEnergy
  rw [normalized_second D F _ V hv (vol V hv) (fun r => x + r • bath z + gravity B (π r)),
    normalized_second D F _ V hv (vol V hv) (fun r => x + r • bath z + gravity B (σ r))]
  exact (fixed_second sm hp _ crit).trans (fixed_second sm hs _ crit).symm

include vol in
theorem stable_all_branches (p8 : StableRays D F cell x)
    (u v : B → ℝ) (nz : u ≠ 0 ∨ v ≠ 0) (π : ℝ → Metric)
    (fix : Fixed (homogeneous D) x (gravity B).toContinuousLinearMap (state 0 0 0 u v) π) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
      hamiltonian D F (cell V) (fun _ => x + r • state 0 0 0 u v + gravity B (π r)))) 0)
      atTop (𝓝 c) := by
  let z : B ⊕ B → ℝ := Sum.elim u v
  have hn : z ≠ 0 := by
    intro h
    rcases nz with h₁ | h₂
    · exact h₁ (funext fun i => congrFun h (.inl i))
    · exact h₂ (funext fun i => congrFun h (.inr i))
  obtain ⟨σ,hs,c,hc,lim⟩ := p8 z hn
  have hp := (restBranch_iff D F cell vol x z π).mpr fix
  refine ⟨c,hc,lim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hv
  exact branch_independence D F cell vol x z hs hp V hv

variable {U : Type} [Fintype U] [DecidableEq U]

/-- The symmetric corrected matrix in (87) is read from second
derivatives of (12) along pure metric momenta. Its coordinates can
differ from the trace or trace-free columns by any change of basis. -/
def CorrectedKinetic (j : (U → ℝ) →ₗ[ℝ] Tensor) : Prop :=
  ∃ (K : Matrix U U ℝ) (c : (U → ℝ) ≃ₗ[ℝ] (U → ℝ)), Kᵀ = K ∧ IsUnit K.det ∧
    ∀ w, deriv (deriv (fun r : ℝ =>
      cellEnergy D F cell 1 (x + r • gravity B (cartesian.read (j w))))) 0 =
        c w ⬝ᵥ K *ᵥ c w

include vol in
theorem spinBlock_of_corrected (j : (U → ℝ) →ₗ[ℝ] Tensor)
    (p9 : CorrectedKinetic D F cell x j) : IsUnit (spinBlock D x j).det := by
  obtain ⟨K,c,sym,reg,diag⟩ := p9
  let M := spinBlock D x j
  have sm := (homogeneous_smooth D).contDiffAt (x := x)
  have ms : Mᵀ = M := Frame.symmetric_block _ (Variation.symmetric sm) _
  have q (u) : u ⬝ᵥ M *ᵥ u = c u ⬝ᵥ K *ᵥ c u := by
    have e := diag u
    simp only [cellEnergy, hamiltonian_constant, vol 1 one_pos, one_mul, line sm] at e
    unfold M spinBlock
    rw [Frame.pairing]
    exact e
  have pair (u v) : u ⬝ᵥ M *ᵥ v = c u ⬝ᵥ K *ᵥ c v := by
    have e := q (u + v)
    simp only [map_add, mulVec_add, dotProduct_add, add_dotProduct] at e
    have swap (A : Matrix U U ℝ) (h : Aᵀ = A) (a b) : b ⬝ᵥ A *ᵥ a = a ⬝ᵥ A *ᵥ b := by
      rw [dotProduct_comm, ← dotProduct_transpose_mulVec, h, dotProduct_comm]
    linarith only [e, q u, q v, swap M ms u v, swap K sym (c u) (c v)]
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v eq
  apply c.injective
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det K).mpr reg)
  funext i
  have atI (w) := pair (c.symm (Pi.single i 1)) w
  simp only [LinearEquiv.apply_symm_apply, single_one_dotProduct] at atI
  rw [← atI, ← atI, eq]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
