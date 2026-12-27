module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMCanonicalFlow
public import FormalizingStuff.CaldeiraLeggettGravity.ADMRigidGenerator
public import FormalizingStuff.CaldeiraLeggettGravity.LocalControl

/-! # The translation generator from local covariance at the background

The metric fixes the multipliers. The other canonical fields may vary
during the translation. We use their values only on open time intervals
where the transformation agrees with a rigid spatial translation.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField

variable {B : Type} (q p : B → ℝ)
local notation "x₀" => background q p

/-- Only the ADM multipliers are needed from the metric pullback. The
auxiliary state has the same metric and multipliers as the actual state,
so the remaining coordinates can be filled arbitrarily for this test. -/
theorem multipliers_of_pullback {k : Fin 3} {z : ℝ → ℝ} {t : ℝ} {w : State B}
    (hz : DifferentiableAt ℝ z t) (pos : 0 ≤ lapseShift w 0)
    (pull : ∀ v u, let L := fderiv ℝ (translateEvent k z) (t,0)
      spacetimeMetric w v u = spacetimeMetric x₀ (L v) (L u)) :
    lapseShift w = unitL + deriv z t • Pi.single k.succ 1 := by
  let aux := state (lapseShift w) (metric w) 0 q p
  have data : BackgroundPullback q p k z t aux := ⟨pull, pos, rfl, rfl, rfl⟩
  exact congrArg lapseShift (background_pullback_eq q p hz data)

variable [Fintype B] {d : ℕ} (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i)) {a b : ℝ}

/-- The exact homogeneous orbit tests used below. They require a family
of smooth displacements supported in the interior, but prescribe no
canonical lift at times where the displacement is varying. -/
def LocalTranslatedBackground (a b : ℝ) : Prop :=
  ∀ (k : Fin 3) (z : ℝ → ℝ), ContDiff ℝ ∞ z → tsupport z ⊆ Ioo a b →
    ∃ y, CanonicalSolution H smooth a b y ∧
      (∀ t ∈ Ioo a b, lapseShift (y t) = unitL + deriv z t • Pi.single k.succ 1) ∧
      (∀ t ∈ Ioo a b, ∀ r : ℝ, z =ᶠ[𝓝 t] (fun _ => r) → strip (y t) = strip x₀)

/-- The three momentum rows of (42) follow by applying the short-loop
estimate to Hamilton's equations in paired canonical coordinates. -/
theorem momentum_of_local_translations (ab : a < b)
    (sol : CanonicalSolution H smooth a b (fun _ => x₀))
    (cov : LocalTranslatedBackground q p H smooth a b) (k : Fin 3) (u : State B) :
    euler (H k.succ) (fun _ => x₀) 0 u = 0 := by
  classical
  have rest : constraintFlow H smooth 0 (canonicalPair B x₀) = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    rw [constraintFlow_apply]
    exact lapse_from_background H smooth q p (static_of_solution q p H smooth ab sol) w
  have zero : constraintFlow H smooth k.succ (canonicalPair B x₀) = 0 := by
    apply zero_of_local_controls _ _ _ (continuous_constraintFlow H smooth 0)
      (continuous_constraintFlow H smooth k.succ) rest ab
    intro z dz supp
    obtain ⟨y, eq, shift, flat⟩ := cov k z dz supp
    refine ⟨fun s => canonicalPair B (y s), ?_,
      fun t ht => paired_derivative H smooth k eq ht (shift t ht)⟩
    intro t ht r hr
    simpa only [canonicalPair_strip] using congrArg (canonicalPair B) (flat t ht r hr)
  rw [← constraintFlow_apply H smooth, zero]
  rfl

/-- The weak generator identity for every compact canonical test at (13).
No generator identity at neighbouring configurations enters the argument. -/
theorem rigid_generator_of_local_translations (ab : a < b)
    (sol : CanonicalSolution H smooth a b (fun _ => x₀))
    (cov : LocalTranslatedBackground q p H smooth a b) : RigidGenerator H x₀ := by
  intro k
  have fixed : translation k (fun _ => x₀) = 0 := by funext y; simp [translation]
  rw [fixed]
  exact (generates_zero_iff _ _ (smooth k.succ)).mpr
    (momentum_of_local_translations q p H smooth ab sol cov k)

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
