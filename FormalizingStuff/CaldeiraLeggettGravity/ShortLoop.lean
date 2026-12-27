module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
A short excursion of a controlled ODE detects the control field at rest.
The paths need only exist separately for each small duration. In particular
there is no differentiation of a family of solutions with respect to duration.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity

/-- In rescaled time the accumulated control is `h • ψ`. If every short
excursion returns to the equilibrium at unit rescaled time, its generator
must vanish there. Only continuity of the two vector fields is needed. -/
theorem zero_of_short_loops {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A G : E → E) (x : E) (ca : Continuous A) (cg : Continuous G) (rest : A x = 0)
    (ψ : ℝ → ℝ) (smooth : ContDiff ℝ 1 ψ) (left : ψ 0 = 0) (right : ψ 1 = 1)
    (bounded : ∀ t, ‖ψ t‖ ≤ 1)
    (loops : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ y : ℝ → E, y 0 = x ∧ y 1 = x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (h • (A (y t) + deriv ψ t • G (y t))) t) :
    G x = 0 := by
  by_contra hn
  let R := ‖G x‖
  have pos : 0 < R := norm_pos_iff.mpr hn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smooth.continuous_deriv le_rfl).continuousOn
  let f := fun w => ‖A w‖ + C * ‖G w - G x‖
  have cf : Continuous f := ca.norm.add (continuous_const.mul (cg.sub continuous_const).norm)
  have near : ∀ᶠ w in 𝓝 x, f w < R / 2 :=
    cf.continuousAt.eventually_lt continuousAt_const (by simpa [f, rest] using half_pos pos)
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhds_iff.mp near
  have small : ∀ᶠ h : ℝ in 𝓝 0, h * (R / 2 + R) < δ :=
    have hc : Continuous (fun h : ℝ => h * (R / 2 + R)) := continuous_id.mul continuous_const
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h, hh, hs, y, y0, y1, dy⟩ :=
    (hp.and ((small.filter_mono nhdsWithin_le_nhds).and loops)).exists
  let e := fun t => y t - x - h • (ψ t • G x)
  let v := fun t => h • (A (y t) + deriv ψ t • (G (y t) - G x))
  have de (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt e (v t) t := by
    simpa only [v, smul_sub, smul_add, add_sub_assoc] using!
      (((dy t ht).sub_const x).sub
        (((smooth.differentiable one_ne_zero t).hasDerivAt.smul_const (G x)).const_smul h))
  -- At contact with the linear barrier the path is still in the δ-ball.
  have estimate : ‖e 1‖ ≤ h * (R / 2) * 1 := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (a := 0) (b := 1) (f := e) (f' := v)
      (B := fun t => h * (R / 2) * t) (B' := fun _ => h * (R / 2))
      (fun t ht => (de t ht).continuousAt.continuousWithinAt)
      (fun t ht => (de t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [e, y0, left])
      (fun t => by simpa using (hasDerivAt_id' t).const_mul (h * (R / 2))) ?_
      (right_mem_Icc.mpr zero_le_one)
    intro t ht contact
    have close : dist (y t) x < δ := by
      rw [dist_eq_norm, show y t - x = e t + h • (ψ t • G x) from (sub_add_cancel _ _).symm]
      refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt ?_ hs)
      rw [contact, norm_smul, Real.norm_of_nonneg hh.le, norm_smul, mul_add]
      exact add_le_add (mul_le_of_le_one_right (mul_nonneg hh.le (half_pos pos).le) ht.2.le)
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left pos.le (bounded t)) hh.le)
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg hh.le]
    apply mul_lt_mul_of_pos_left _ hh
    refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt ?_ (show f (y t) < R / 2 from
      sub (Metric.mem_ball.mpr close)))
    rw [norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hC t (Ico_subset_Icc_self ht))
      (norm_nonneg _))
  have impossible : h * R ≤ h * (R / 2) := by
    simpa [e, y1, right, norm_smul, Real.norm_of_nonneg hh.le] using estimate
  exact (mul_lt_mul_of_pos_left (half_lt_self pos) hh).not_ge impossible

end FormalizingStuff.CaldeiraLeggettGravity
