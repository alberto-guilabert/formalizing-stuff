module

public import FormalizingStuff.CaldeiraLeggettGravity.ShortLoop
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # From smooth displacements with interior support to short loops -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity

/-- It suffices to know the state on the flat parts of smooth displacements.
The two constant values of the displacement may differ. The return portion
of the bump makes the displacement vanish near both physical endpoints. -/
theorem zero_of_local_controls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A G : E → E) (x : E) (ca : Continuous A) (cg : Continuous G) (rest : A x = 0)
    {a b : ℝ} (ab : a < b)
    (cov : ∀ z : ℝ → ℝ, ContDiff ℝ ∞ z → tsupport z ⊆ Ioo a b →
      ∃ y : ℝ → E, (∀ t ∈ Ioo a b, ∀ r : ℝ, z =ᶠ[𝓝 t] (fun _ => r) → y t = x) ∧
        ∀ t ∈ Ioo a b, HasDerivAt y (A (y t) + deriv z t • G (y t)) t) :
    G x = 0 := by
  let ψ : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  have zero : ⇑ψ =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    apply ψ.zero_of_le_dist
    rw [Real.dist_eq]
    exact le_trans (show ψ.rOut ≤ -(t - 1) by change 1 / 2 ≤ _; linarith) (neg_le_abs _)
  have diff : ContDiff ℝ 1 ⇑ψ := ψ.contDiff (n := 1)
  apply zero_of_short_loops A G x ca cg rest ψ diff zero.eq_of_nhds
    ψ.eventuallyEq_one.eq_of_nhds (fun t => by rw [Real.norm_of_nonneg ψ.nonneg]; exact ψ.le_one)
  obtain ⟨c, ac, cb⟩ := exists_between ab
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp, (gt_mem_nhds (show 0 < (b - c) / 2 by linarith) :
    ∀ᶠ h in 𝓝 0, h < (b - c) / 2).filter_mono nhdsWithin_le_nhds] with h hh hs
  let σ := fun t : ℝ => (t - c) / h
  let τ := fun s : ℝ => c + h * s
  have inv (s) : σ (τ s) = s := by simp [σ, τ, hh.ne']
  let z := fun t => h * ψ (σ t)
  have ds : ContDiff ℝ ∞ σ := (contDiff_id.sub contDiff_const).div_const h
  have dz : ContDiff ℝ ∞ z := contDiff_const.mul (ψ.contDiff.comp ds)
  have inside : Icc c (c + h * 2) ⊆ Ioo a b := by
    intro t ht
    exact ⟨ac.trans_le ht.1, ht.2.trans_lt (by linarith)⟩
  have supp : tsupport z ⊆ Ioo a b := by
    refine Subset.trans (closure_minimal ?_ isClosed_Icc) inside
    intro t ht
    have small : dist (σ t) 1 < 1 / 2 := by
      by_contra! hdist
      exact ht (show z t = 0 by unfold z; rw [ψ.zero_of_le_dist hdist, mul_zero])
    rw [Real.dist_eq, abs_lt] at small
    have lo := (le_div_iff₀ hh).mp (show 0 ≤ (t - c) / h from
      (show 0 ≤ σ t by linarith))
    have hi := (div_le_iff₀ hh).mp (show (t - c) / h ≤ 2 from
      (show σ t ≤ 2 by linarith))
    exact ⟨by linarith, by linarith⟩
  obtain ⟨y,flat,dy⟩ := cov z dz supp
  have interior (s) (hs : s ∈ Icc (0 : ℝ) 1) : τ s ∈ Ioo a b := by
    apply inside
    exact ⟨le_add_of_nonneg_right (mul_nonneg hh.le hs.1),
      add_le_add_right (mul_le_mul_of_nonneg_left (hs.2.trans (by norm_num)) hh.le) c⟩
  have back (s r : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hr : ⇑ψ =ᶠ[𝓝 s] (fun _ => r)) :
      y (τ s) = x := by
    apply flat _ (interior s hs) (h * r)
    have tend : Tendsto σ (𝓝 (τ s)) (𝓝 s) := by
      simpa only [inv] using (ds.continuous.tendsto (τ s))
    exact (hr.comp_tendsto tend).mono fun t ht => congrArg (h * ·) ht
  refine ⟨y ∘ τ, back 0 0 (left_mem_Icc.mpr zero_le_one) zero,
    back 1 1 (right_mem_Icc.mpr zero_le_one) ψ.eventuallyEq_one, ?_⟩
  intro s hs
  have dt : HasDerivAt τ h s := by
    simpa [τ] using (((hasDerivAt_id' s).const_mul h).const_add c)
  have rate : deriv z (τ s) = deriv ψ s := by
    have chain := ((dz.differentiable (by simp) (τ s)).hasDerivAt.comp s dt)
    have eq : z ∘ τ = fun r => h * ψ r := by funext r; simp [z, inv]
    rw [eq] at chain
    apply mul_right_cancel₀ hh.ne'
    rw [chain.unique (((diff.differentiable one_ne_zero s).hasDerivAt).const_mul h), mul_comm]
  have velocity := (dy _ (interior s hs)).scomp s dt
  rw [rate] at velocity
  exact velocity

end FormalizingStuff.CaldeiraLeggettGravity
