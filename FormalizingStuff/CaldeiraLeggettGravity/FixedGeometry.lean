module

public import FormalizingStuff.CaldeiraLeggettGravity.Hessian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Abel

/-! # Solving the zero metric velocity constraint

The finite momentum space here is the whole space tested by the
constraint. A single mode of a nonlinear field theory need not be
closed under this procedure.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology

namespace FormalizingStuff.CaldeiraLeggettGravity
namespace Variation

variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype C] [DecidableEq C]

private theorem local_solve {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    (f : V → V) (hf : ContDiffAt ℝ 1 f 0) (h0 : f 0 = 0)
    (hinj : ∀ x, fderiv ℝ f 0 x = 0 → x = 0) :
    ∃ g : V → V, g 0 = 0 ∧ ContDiffAt ℝ 1 g 0 ∧ ∀ᶠ y in 𝓝 0, f (g y) = y := by
  have ker : (fderiv ℝ f 0).toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr hinj
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ f 0) ker
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp ker)))
  have d : HasFDerivAt f (e : V →L[ℝ] V) 0 := (hf.differentiableAt one_ne_zero).hasFDerivAt
  let l := hf.toOpenPartialHomeomorph f d one_ne_zero
  have ht : f 0 ∈ l.target := hf.image_mem_toOpenPartialHomeomorph_target d one_ne_zero
  refine ⟨hf.localInverse d one_ne_zero, ?_, ?_, ?_⟩
  · simpa only [h0] using hf.localInverse_apply_image d one_ne_zero
  · simpa only [h0] using hf.to_localInverse d one_ne_zero
  · rw [h0] at ht
    filter_upwards [l.open_target.mem_nhds ht] with y hy
    exact l.right_inv hy

/-- In a finite momentum chart, P9 makes Hamilton's velocity equation
locally solvable along every environmental line. -/
theorem solve_velocity {H : E → ℝ} {b : E} (smooth : ContDiffAt ℝ 2 H b)
    (A : (C → ℝ) →ₗ[ℝ] E) (rest : ∀ u, fderiv ℝ H b (A u) = 0)
    (hk : IsUnit (Frame.block (hessian H b) A A).det) (z : E) :
    ∃ π : ℝ → C → ℝ, π 0 = 0 ∧ ContDiffAt ℝ 1 π 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u, fderiv ℝ H (b + r • z + A (π r)) (A u) = 0 := by
  let X := ℝ × (C → ℝ)
  let W : X → E := fun x => b + x.1 • z + A x.2
  let f : X → X := fun x => (x.1, fun i => fderiv ℝ H (W x) (A (Pi.single i 1)))
  have hw : W 0 = b := by simp [W]
  have cw : ContDiffAt ℝ 1 W 0 :=
    (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_const)).add
      ((A.toContinuousLinearMap.contDiff.contDiffAt).comp _ contDiffAt_snd)
  have cf : ContDiffAt ℝ 1 f 0 := by
    refine contDiffAt_fst.prodMk (contDiffAt_pi.mpr fun i => ?_)
    have hh : ContDiffAt ℝ 1 (fderiv ℝ H) (W 0) := by
      rw [hw]
      exact smooth.fderiv_right (by norm_num)
    exact (hh.comp _ cw).clm_apply contDiffAt_const
  have h0 : f 0 = 0 := Prod.ext rfl (funext fun i => by simp only [f, hw, rest, Pi.zero_apply, Prod.snd_zero])
  have inj : ∀ x, fderiv ℝ f 0 x = 0 → x = 0 := by
    rintro ⟨r, p⟩ h
    have hd : HasDerivAt (fun t : ℝ => f (t • (r, p))) 0 0 := by
      have hline : HasDerivAt (fun t : ℝ => t • (r, p)) (r, p) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (r, p)
      rw [← h]
      exact (cf.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hr : r = 0 := by
      have hfst := (ContinuousLinearMap.fst ℝ ℝ (C → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
      have hline := (hasDerivAt_id' (0 : ℝ)).mul_const r
      simpa using hline.unique hfst
    subst r
    have hK : Frame.block (hessian H b) A A *ᵥ p = 0 := by
      funext i
      have hs := (ContinuousLinearMap.snd ℝ ℝ (C → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hd
      have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hs
      have hw' : HasDerivAt (fun t : ℝ => W (t • ((0 : ℝ), p))) (A p) 0 := by
        simpa [W] using ((hasDerivAt_id' (0 : ℝ)).smul_const (A p)).const_add b
      have dh := (derivative_covector smooth (by simp [W]) hw').clm_apply
        (hasDerivAt_const (0 : ℝ) (A (Pi.single i 1)))
      have he := dh.unique hi
      rw [map_zero, add_zero, symmetric smooth, ← Frame.pairing, single_dotProduct, one_mul] at he
      exact he
    have hp := congrArg (fun y => (Frame.block (hessian H b) A A)⁻¹ *ᵥ y) hK
    simp only [mulVec_mulVec, nonsing_inv_mul _ hk, one_mulVec, mulVec_zero] at hp
    exact Prod.ext rfl hp
  obtain ⟨g,hg,cg,inv⟩ := local_solve f cf h0 inj
  let l : ℝ → X := fun r => (r, 0)
  have cl : ContDiffAt ℝ 1 l 0 := contDiffAt_id.prodMk contDiffAt_const
  have hgl : ContDiffAt ℝ 1 g (l 0) := cg
  refine ⟨fun r => (g (l r)).2, by simp [l, show g (0, 0) = 0 from hg],
    contDiffAt_snd.comp _ (hgl.comp _ cl), ?_⟩
  have ht : Tendsto l (𝓝 0) (𝓝 0) := cl.continuousAt
  filter_upwards [ht.eventually inv] with r hr
  have hf : (g (l r)).1 = r := congrArg Prod.fst hr
  intro u
  have he : ∀ i, fderiv ℝ H (b + r • z + A (g (l r)).2) (A (Pi.single i 1)) = 0 := by
    intro i
    simpa only [f, W, hf, Pi.zero_apply, show (l r).2 = 0 from rfl] using congrFun (congrArg Prod.snd hr) i
  have hu : u = ∑ i, u i • Pi.single i (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hu]
  simp only [map_sum, map_smul, he, smul_zero, Finset.sum_const_zero]


variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The constraint is imposed before differentiation. A is the insertion
of the *full* metric momentum space. -/
def Fixed (H : E → ℝ) (b : E) (A : U →L[ℝ] E) (z : E) (π : ℝ → U) : Prop :=
  π 0 = 0 ∧ ContDiffAt ℝ 1 π 0 ∧
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u, fderiv ℝ H (b + r • z + A (π r)) (A u) = 0

theorem fixed_first {H : E → ℝ} {b z : E} {A : U →L[ℝ] E} {π : ℝ → U}
    (smooth : ContDiffAt ℝ 2 H b) (fix : Fixed H b A z π) :
    deriv (fun r : ℝ => H (b + r • z + A (π r))) =ᶠ[𝓝 0]
      fun r => fderiv ℝ H (b + r • z + A (π r)) z := by
  obtain ⟨h0,c,stat⟩ := fix
  have ht : Tendsto (fun r : ℝ => b + r • z + A (π r)) (𝓝 0) (𝓝 b) := by
    simpa [h0] using! (continuousAt_const (y := b) |>.add
      (continuousAt_id.smul (continuousAt_const (y := z))) |>.add
        (A.continuous.continuousAt.comp c.continuousAt)).tendsto
  filter_upwards [ht.eventually (smooth.eventually (by simp)), c.eventually (by simp), stat]
    with r hr cr sr
  have hd : HasDerivAt (fun t : ℝ => b + t • z + A (π t)) (z + A (deriv π r)) r := by
    simpa [Function.comp_def] using! (((hasDerivAt_id' r).smul_const z).const_add b).add
      (A.hasFDerivAt.comp_hasDerivAt r (cr.differentiableAt one_ne_zero).hasDerivAt)
  simpa only [Function.comp_def, map_add, sr, add_zero] using
    ((hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hd).deriv

/-- Envelope identity for any critical tangent w. Neither uniqueness
of the nonlinear branch nor an inverse for the full Hessian is needed. -/
theorem fixed_second {H : E → ℝ} {b z : E} {A : U →L[ℝ] E} {π : ℝ → U}
    (smooth : ContDiffAt ℝ 2 H b) (fix : Fixed H b A z π)
    (w : U) (crit : ∀ u, hessian H b (z + A w) (A u) = 0) :
    deriv (deriv (fun r : ℝ => H (b + r • z + A (π r)))) 0 =
      hessian H b (z + A w) (z + A w) := by
  rw [(fixed_first smooth fix).deriv_eq]
  obtain ⟨h0,c,stat⟩ := fix
  have hd : HasDerivAt (fun t : ℝ => b + t • z + A (π t)) (z + A (deriv π 0)) 0 := by
    simpa [Function.comp_def] using! (((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add b).add
      (A.hasFDerivAt.comp_hasDerivAt 0 (c.differentiableAt one_ne_zero).hasDerivAt)
  have ht := velocity_tangent smooth (by simp [h0]) hd (A w) (stat.mono fun _ h => h w)
  have he := ((derivative_covector smooth (by simp [h0]) hd).clm_apply
    (hasDerivAt_const (0 : ℝ) z)).deriv
  rw [he, map_zero, add_zero]
  calc
    _ = hessian H b (z + A (deriv π 0)) (z + A w) := by
      rw [map_add (hessian H b _), ht, add_zero]
    _ = _ := by
      rw [symmetric smooth, map_add (hessian H b _), crit, add_zero,
        map_add (hessian H b _), crit, add_zero]

/-- Positivity of the nonlinear fixed-geometry variation on one environmental
line. In the homogeneous case H is the density per unit volume. -/
def FixedPositive (H : E → ℝ) (b : E) (A : U →L[ℝ] E) (z : E) : Prop :=
  ∀ π, Fixed H b A z π →
    0 < deriv (deriv (fun r : ℝ => H (b + r • z + A (π r)))) 0

/-- The finite conclusion uses P9 to exclude vacuous positivity. -/
theorem constrained_positive {H : E → ℝ} {b z : E} (smooth : ContDiffAt ℝ 2 H b)
    (A : (C → ℝ) →ₗ[ℝ] E) (rest : ∀ u, fderiv ℝ H b (A u) = 0)
    (hk : IsUnit (Frame.block (hessian H b) A A).det)
    (positive : FixedPositive H b A.toContinuousLinearMap z)
    (w : C → ℝ) (crit : ∀ u, hessian H b (z + A w) (A u) = 0) :
    0 < hessian H b (z + A w) (z + A w) := by
  obtain ⟨π, hp⟩ := solve_velocity smooth A rest hk z
  have fix : Fixed H b A.toContinuousLinearMap z π := hp
  exact (fixed_second smooth fix w crit) ▸ positive π fix

end Variation
end FormalizingStuff.CaldeiraLeggettGravity
