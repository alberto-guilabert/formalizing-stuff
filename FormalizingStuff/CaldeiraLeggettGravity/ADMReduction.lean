module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMBath
import Mathlib.Tactic.Abel

/-! # Reduction of the homogeneous canonical variables

Keep all six metric components and the whole bath together. The identity
projector is the single-block specialization of the spin theorem. This
does not assert separate rotation-adapted oscillator bases.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open Variation FourierStability SpatialMomentum

variable {B : Type} [Fintype B] {d : ℕ}
    (D : Energy B d) (x : State B)

private def oneSpin : Spin (Measure.dirac (1 : Unit)) (homogeneous D) x where
  ρ _ := ContinuousLinearEquiv.refl ℝ _
  inverse _ := rfl
  χ _ := 1
  real_char _ := rfl
  integrable _ := by simp
  invariant _ _ := Eventually.of_forall fun _ => rfl

private theorem one_proj (y) : (oneSpin D x).proj y = y := by
  simp [Spin.proj, project, oneSpin]

private def whole : MomentumFrames (Measure.dirac (1 : Unit)) (homogeneous D) x (gravity B) where
  I := Unit
  C _ := Fin 6
  finite _ := inferInstance
  dec _ := inferInstance
  spin _ := oneSpin D x
  J _ := gravity B
  all := by
    intro u hu
    have h := hu ()
    rw [one_proj] at h
    exact congrArg momentum h
  inside := fun _ v => one_proj _ _ _
  span := fun _ u => ⟨u, one_proj _ _ _⟩
  includeπ := fun _ u => ⟨u,rfl⟩

def liftSpace (L : Metric →ₗ[ℝ] State B) : Submodule ℝ (State B) :=
  LinearMap.range ((liftFrame L).position.coprod (liftFrame L).impulse)

/-- P8 on unshifted environmental rays suffices. The graph changes the
momentum branch by a linear function of the perturbation parameter. -/
theorem lift_stability (L : Metric →ₗ[ℝ] State B) (F : Flux B d)
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    (p8 : ∀ q p : B → ℝ, q ≠ 0 ∨ p ≠ 0 → ∀ π,
      Fixed (homogeneous D) x (gravity B).toContinuousLinearMap (state 0 0 0 q p) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D F (cell V) (fun _ => x + r • state 0 0 0 q p + gravity B (π r)))) 0)
          atTop (𝓝 c)) :
    HomogeneousStability (homogeneous D) x (gravity B) (liftSpace L) := by
  rintro z ⟨⟨q,p⟩,rfl⟩ hn π hπ
  change (liftFrame L).bath q p ≠ 0 at hn
  change Fixed _ _ _ ((liftFrame L).bath q p) π at hπ
  have nz : q ≠ 0 ∨ p ≠ 0 := by
    by_contra! h
    exact hn (by simp [Frame.bath, h.1, h.2])
  let w := -((liftGraph L)ᵀ *ᵥ p)
  let ψ := fun r : ℝ => r • w + π r
  have hb : (liftFrame L).bath q p = state 0 0 0 q p + gravity B w := by
    rw [lift_bath]
    funext i
    rcases i with i | i | i | i | i <;> simp [gravity, state, w]
  have he (r : ℝ) : x + r • (liftFrame L).bath q p + gravity B (π r) =
      x + r • state 0 0 0 q p + gravity B (ψ r) := by
    rw [hb, smul_add, show ψ r = _ from rfl, map_add, map_smul]
    abel
  have fix : Fixed (homogeneous D) x (gravity B).toContinuousLinearMap (state 0 0 0 q p) ψ := by
    refine ⟨by simp [ψ, hπ.1], (contDiffAt_id.smul contDiffAt_const).add hπ.2.1, ?_⟩
    filter_upwards [hπ.2.2] with r hr
    intro u
    change fderiv ℝ _ (x + r • state 0 0 0 q p + gravity B (ψ r)) _ = _
    rw [← he]
    exact hr u
  obtain ⟨c,hc,lim⟩ := p8 q p nz ψ fix
  refine ⟨c,hc,lim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hv
  change V⁻¹ * deriv (deriv (fun r : ℝ => hamiltonian D F (cell V)
      (fun _ => x + r • state 0 0 0 q p + gravity B (ψ r)))) 0 =
    V⁻¹ * deriv (deriv (fun r : ℝ => V * homogeneous D
      (x + r • (liftFrame L).bath q p + gravity B (π r)))) 0
  simp only [hamiltonian_constant, vol V hv, he]

def bathSpace (T : State B →ₗ[ℝ] State B) : Submodule ℝ (State B) :=
  liftSpace (evenMetric T)

/-- P8 on unshifted environmental rays suffices. The graph changes the
momentum branch by a linear function of the perturbation parameter. -/
theorem shifted_stability (T : State B →ₗ[ℝ] State B) (F : Flux B d)
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    (p8 : ∀ q p : B → ℝ, q ≠ 0 ∨ p ≠ 0 → ∀ π,
      Fixed (homogeneous D) x (gravity B).toContinuousLinearMap (state 0 0 0 q p) π →
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun V => V⁻¹ * deriv (deriv (fun r : ℝ =>
        hamiltonian D F (cell V) (fun _ => x + r • state 0 0 0 q p + gravity B (π r)))) 0)
          atTop (𝓝 c)) :
    HomogeneousStability (homogeneous D) x (gravity B) (bathSpace T) :=
  lift_stability D x (evenMetric T) F cell vol p8

/-- Whole homogeneous canonical sector, using (35) on a cell of volume
one. The P9 tests concern the trace and traceless momentum columns.
The rotation law enters through the regulated action on pure momenta. -/
theorem reduction [DecidableEq B] (T : State B →ₗ[ℝ] State B) (F : Flux B d)
    (cell : ℝ → Set Wave) (vol : ∀ V > 0, volume.real (cell V) = V)
    {a b : ℝ} (ab : a < b) (ρ : Tensor → State B ≃ₗ[ℝ] State B)
    (bg : ∀ R ∈ SO, ρ R x = x)
    (l : ∀ R ∈ SO, ∀ y, lapseShift y = 0 → lapseShift (ρ R y) = 0)
    (geom : ∀ R ∈ SO, ∀ y, metric (ρ R y) = rotateMetric R (metric y))
    (inv : ∀ R ∈ SO, ∀ y v, action D F (cell 1) a b (fun t _ => ρ R (y + t • v)) =
      action D F (cell 1) a b (fun t _ => y + t • v))
    (tx : T x = x) (sq : ∀ y, T (T y) = y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (tm : ∀ y, metric (T y) = metric y)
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
    ∃ X : Exchange B, ((timeFrame T).exchange X).Connected (homogeneous D) x T 1 1 := by
  have hv : volume.real (cell 1) ≠ 0 := by rw [vol 1 one_pos]; exact one_ne_zero
  have sym := time_affine D F (cell 1) a b T hv rev
  have rot := rotations D x F cell vol ab ρ bg l geom inv
  have k := full D x rot p0 p2
  have p9 : (whole D x).P9 := fun _ => k
  have h8 := shifted_stability D x T F cell vol p8
  have rest := rest_of_action D F (cell 1) a b x ab hv p6
  have ht (h) : T ((timeFrame T).metric h) = (timeFrame T).metric ((1 : ℝ) • h) := by
    rw [one_smul]
    exact even_fixed T sq h
  have hp (π) : T ((timeFrame T).momentum π) = (timeFrame T).momentum ((-1 : ℝ) • π) := by
    rw [neg_one_smul]
    exact reverse_gravity ab sym sq tl tm π
  obtain ⟨A,_,act⟩ := bath_reversal T tm sq tl (sym.signed ab (homogeneous_smooth D).continuous)
  have blocks (q p : B → ℝ) : T ((timeFrame T).bath q p) =
      (timeFrame T).bath (A *ᵥ q + (0 : Matrix B B ℝ) *ᵥ p)
        ((0 : Matrix B B ℝ) *ᵥ q + (-Aᵀ) *ᵥ p) := by
    simp only [zero_mulVec, add_zero, zero_add, neg_mulVec, act]
  let _ : IsInvInvariant (Measure.dirac (1 : Unit)) :=
    ⟨by change (Measure.dirac (1 : Unit)).map id = _; rw [Measure.map_id]⟩
  exact Frame.homogeneous_reduction (whole D x) () (timeFrame T) (1 : Matrix (Fin 6) (Fin 6) ℝ)
    (homogeneous_smooth D).contDiffAt (homogeneous_smooth D).continuous rest h8 p9 rfl
    (fun q p => ⟨(q,p),rfl⟩) (fun _ _ _ => one_proj D x _) ab sym tx sq (Or.inl rfl)
    ht hp (canonical T) A 0 0 (-Aᵀ) blocks

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
