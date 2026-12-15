module

public import FormalizingStuff.CaldeiraLeggettGravity.Cell
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform estimates on a compact time interval, (21)–(23) and (A5) -/

@[expose] public section
noncomputable section
open scoped SchwartzMap
open MeasureTheory Filter Topology

namespace FormalizingStuff.CaldeiraLeggettGravity.Cell
variable {T X : Type*} [TopologicalSpace T] [CompactSpace T]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A compact family in Schwartz space admits one bound for each
spatial derivative order, uniformly in t and x. Applied to the time
derivative family at n = 0 this also controls the time derivative. -/
theorem schwartz_decay (f : T → 𝓢(X, ℝ)) (hf : Continuous f) (n : ℕ) :
    ∃ C : ℝ, ∀ t x,
      ‖iteratedFDeriv ℝ n (f t) x‖ ≤ C / (1 + ‖x‖ ^ 2) ^ 2 := by
  let b := fun k t => SchwartzMap.seminorm ℝ k n (f t)
  have hb (k) : Continuous (b k) :=
    ((schwartz_withSeminorms ℝ X ℝ).continuous_seminorm (k, n)).comp hf
  have hc : Continuous (fun t => b 0 t + 2 * b 2 t + b 4 t) :=
    ((hb 0).add (continuous_const.mul (hb 2))).add (hb 4)
  obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
  refine ⟨C, fun t x => ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans _ (hC (Set.mem_range_self t))
  dsimp only [b]
  linarith only [SchwartzMap.le_seminorm ℝ 0 n (f t) x,
    SchwartzMap.le_seminorm ℝ 2 n (f t) x, SchwartzMap.le_seminorm ℝ 4 n (f t) x]

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [μ.HasTemperateGrowth]

/-- Uniform L¹ control, including every restriction to a cell. -/
theorem uniform_integrals (f : T → 𝓢(X, ℝ)) (hf : Continuous f) :
    ∃ C : ℝ, ∀ t (s : Set X), ‖∫ x in s, f t x ∂μ‖ ≤ C := by
  have hc : Continuous (fun t => ‖(f t).toLp 1 μ‖) :=
    ((SchwartzMap.toLpCLM ℝ ℝ 1 μ).continuous.comp hf).norm
  obtain ⟨C, hC⟩ := (isCompact_range hc).bddAbove
  refine ⟨C, fun t s => ?_⟩
  calc
    _ ≤ ∫ x in s, ‖f t x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f t x‖ ∂μ :=
      setIntegral_le_integral ((f t).integrable.norm) (Eventually.of_forall fun x => norm_nonneg _)
    _ = ‖(f t).toLp 1 μ‖ := by
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [(f t).coeFn_toLp 1 μ] with x hx using congrArg norm hx.symm
    _ ≤ C := hC (Set.mem_range_self t)

/-- The correction to the homogeneous projection is O(1/V) for a
localized field, uniformly in time and independently of cell shape. -/
theorem uniform_average (f : T → 𝓢(X, ℝ)) (hf : Continuous f) :
    ∃ C : ℝ, ∀ t (s : Set X) (V : ℝ), 0 < V →
      ‖(∫ x in s, f t x ∂μ) / V‖ ≤ C / V := by
  obtain ⟨C, hC⟩ := uniform_integrals μ f hf
  refine ⟨C, fun t s V hV => ?_⟩
  rw [norm_div, Real.norm_of_nonneg hV.le]
  exact div_le_div_of_nonneg_right (hC t s) hV.le

/-- The numerator of an averaged jet. A spatial derivative has zero
homogeneous projection and zero full-space integral by integration by
parts. For other jets retain the complete cell integral. -/
def JetAverage (s : ℝ → Set X) (f : T → 𝓢(X, ℝ)) (A : ℝ → T → ℝ) : Prop :=
  ∀ t, (∀ V, A V t = ∫ x in s V, f t x ∂μ) ∨
    ((∀ V, A V t = 0) ∧ (∫ x, f t x ∂μ) = 0)

omit [TopologicalSpace T] [CompactSpace T] [BorelSpace X]
  [SecondCountableTopology X] [μ.HasTemperateGrowth] in
private theorem average_bound (s : ℝ → Set X) (f : T → 𝓢(X, ℝ))
    (A : ℝ → T → ℝ) (ha : JetAverage μ s f A)
    (C : ℝ) (hc : ∀ t (u : Set X), ‖∫ x in u, f t x ∂μ‖ ≤ C) (t : T) (V : ℝ) :
    ‖A V t‖ ≤ C := by
  rcases ha t with h | ⟨h, _⟩
  · rw [h]
    exact hc t _
  · rw [h]
    simpa using hc t ∅

omit [TopologicalSpace T] [CompactSpace T] in
private theorem average_limit (s : ℝ → Set X) (hs : ∀ V, MeasurableSet (s V))
    (cover : ∀ x, ∀ᶠ V in atTop, x ∈ s V) (f : T → 𝓢(X, ℝ))
    (A : ℝ → T → ℝ) (ha : JetAverage μ s f A) (t : T) :
    Tendsto (fun V => A V t) atTop (𝓝 (∫ x, f t x ∂μ)) := by
  rcases ha t with h | ⟨h, hz⟩
  · simp_rw [h]
    exact exhaust s hs cover _ (f t).integrable
  · simp_rw [h, hz]
    exact tendsto_const_nhds

/-- A single monomial of (30) decouples after integration over compact
time. The domination is derived from compact Schwartz families for the
two jets and their product. Only measurability of the error is required. -/
theorem integrated_split [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (s : ℝ → Set X) (hs : ∀ V, MeasurableSet (s V))
    (cover : ∀ x, ∀ᶠ V in atTop, x ∈ s V) (vol : ∀ V > 0, μ.real (s V) = V)
    (a b : T → ℝ) (ha : Continuous a) (hb : Continuous b)
    (f g fg : T → 𝓢(X, ℝ)) (hf : Continuous f) (hg : Continuous g)
    (hfg : Continuous fg) (prod : ∀ t x, fg t x = f t x * g t x)
    (A B : ℝ → T → ℝ) (hA : JetAverage μ s f A) (hB : JetAverage μ s g B)
    (err : ℝ → T → ℝ)
    (he : ∀ V > 0, ∀ t, err V t =
      (∫ x in s V, (a t + f t x) * (b t + g t x) ∂μ) -
      (V * (a t + A V t / V) * (b t + B V t / V) + (∫ x, f t x * g t x ∂μ)))
    (hm : ∀ᶠ V in atTop, AEStronglyMeasurable (err V) ν) :
    Tendsto (fun V => ∫ t, err V t ∂ν) atTop (𝓝 0) := by
  obtain ⟨F, hF⟩ := uniform_integrals μ f hf
  obtain ⟨G, hG⟩ := uniform_integrals μ g hg
  obtain ⟨P, hP⟩ := uniform_integrals μ fg hfg
  obtain ⟨α, hα⟩ := (isCompact_range ha.norm).bddAbove
  obtain ⟨β, hβ⟩ := (isCompact_range hb.norm).bddAbove
  have hi (t) : Integrable (fun x => f t x * g t x) μ := by
    simp_rw [← prod]
    exact (fg t).integrable
  apply time_limit err (fun _ => α * (G + G) + β * (F + F) + (P + P) + F * G)
    (integrable_const _) hm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV
    refine Eventually.of_forall fun t => ?_
    have hv : 0 < V := lt_of_lt_of_le zero_lt_one hV
    have hfin : μ (s V) ≠ ⊤ := fun h => hv.ne' (by rw [← vol V hv]; simp [measureReal_def, h])
    have fa := average_bound μ s f A hA F hF t V
    have gb := average_bound μ s g B hB G hG t V
    have heq : err V t =
        a t * ((∫ x in s V, g t x ∂μ) - B V t) +
        b t * ((∫ x in s V, f t x ∂μ) - A V t) +
        ((∫ x in s V, fg t x ∂μ) - (∫ x, fg t x ∂μ)) - A V t * B V t / V := by
      rw [he V hv, expand (s V) hfin _ _ _ _ (f t).integrable.integrableOn
        (g t).integrable.integrableOn (hi t).integrableOn, vol V hv]
      simp_rw [prod]
      field_simp
      ring
    rw [heq]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]
          exact mul_le_mul (hα (Set.mem_range_self t))
            ((norm_sub_le _ _).trans (add_le_add (hG t _) gb)) (norm_nonneg _)
            ((norm_nonneg (a t)).trans (hα (Set.mem_range_self t)))
        · rw [norm_mul]
          exact mul_le_mul (hβ (Set.mem_range_self t))
            ((norm_sub_le _ _).trans (add_le_add (hF t _) fa)) (norm_nonneg _)
            ((norm_nonneg (b t)).trans (hβ (Set.mem_range_self t)))
      · exact (norm_sub_le _ _).trans (add_le_add (hP t _) (by simpa using hP t Set.univ))
    · rw [norm_div, Real.norm_of_nonneg hv.le]
      apply (div_le_self (norm_nonneg _) hV).trans
      rw [norm_mul]
      exact mul_le_mul fa gb (norm_nonneg _) ((norm_nonneg _).trans fa)
  · refine Eventually.of_forall fun t => ?_
    apply (split s hs cover vol (a t) (b t) _ _ (f t).integrable (g t).integrable
      (hi t) _ _ (average_limit μ s hs cover f A hA t) (average_limit μ s hs cover g B hB t)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hv using (he V hv t).symm

/-- Assemble (43) for a finite jet expansion. Include the first variation
and boundary terms in the finite list of errors, in addition to the bulk
terms handled by integrated_split. -/
theorem action_limit {I : Type*} [Fintype I] (S bulk cell : ℝ → ℝ)
    (c : I → ℝ) (err : I → ℝ → ℝ)
    (expansion : ∀ V > 0, S V - (V * cell V + bulk V) = ∑ i, c i * err i V)
    (vanish : ∀ i, Tendsto (err i) atTop (𝓝 0)) :
    Tendsto (fun V => S V - (V * cell V + bulk V)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum (s := Finset.univ) (fun i _ => (vanish i).const_mul (c i))
  simp only [mul_zero, Finset.sum_const_zero] at h
  exact h.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
                     exact (expansion V hV).symm)

/-- A symmetry of the regulated action passes to the asymptotic action,
including spatial rotations (46) and time reversal (88). -/
theorem transfer_symmetry (S S' A A' : ℝ → ℝ)
    (invariant : ∀ V > 0, S' V = S V)
    (h : Tendsto (fun V => S V - A V) atTop (𝓝 0))
    (h' : Tendsto (fun V => S' V - A' V) atTop (𝓝 0)) :
    Tendsto (fun V => A' V - A V) atTop (𝓝 0) := by
  have ht := h.sub h'
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  rw [invariant V hV]
  ring

end FormalizingStuff.CaldeiraLeggettGravity.Cell
