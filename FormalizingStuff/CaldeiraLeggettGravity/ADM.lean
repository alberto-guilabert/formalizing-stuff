module

public import FormalizingStuff.CaldeiraLeggettGravity.HomogeneousReduction
import Mathlib.Tactic.Ring

/-! # The bulk ADM density

E holds the fields and spatial jets at a point. J holds the canonical
jets through the chosen order. The linear maps extract the multipliers
and canonical jets. For homogeneous data the positive-order jets vanish.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology

namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- The four constraints in (9). Index 0 is the Hamiltonian constraint,
and the other three entries are the momentum constraints. -/
structure ADM (E J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] where
  jet : E →L[ℝ] J
  multiplier : Fin 4 → E →L[ℝ] ℝ
  constraint : Fin 4 → J → ℝ
  regular : ∀ i, ContDiff ℝ 2 (constraint i)

namespace ADM
variable (D : ADM E J)

def energy (x : E) := ∑ i, D.multiplier i x * D.constraint i (D.jet x)

theorem smooth : ContDiff ℝ 2 D.energy :=
  ContDiff.sum fun i _ => (D.multiplier i).contDiff.mul ((D.regular i).comp D.jet.contDiff)

def first (x u : E) (i : Fin 4) :=
  fderiv ℝ (D.constraint i) (D.jet x) (D.jet u)

def second (x u : E) (i : Fin 4) :=
  hessian (D.constraint i) (D.jet x) (D.jet u) (D.jet u)

private theorem straight (x u : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • u) u t := by
  simpa using ((hasDerivAt_id' t).smul_const u).const_add x

private theorem dc (x u : E) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun r : ℝ => D.constraint i (D.jet (x + r • u)))
      (D.first (x + t • u) u i) t :=
  (((D.regular i).differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t
    (D.jet.hasFDerivAt.comp_hasDerivAt t (straight x u t))

theorem linear (x u : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => D.energy (x + r • u))
      (∑ i, (D.multiplier i u * D.constraint i (D.jet (x + t • u)) +
        D.multiplier i (x + t • u) * D.first (x + t • u) u i)) t := by
  unfold energy
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((D.multiplier i).hasFDerivAt.comp_hasDerivAt t (straight x u t)).fun_mul (D.dc x u i t)

/-- Product rule before specializing to unit lapse and zero shift. -/
theorem hessian_eq (x u : E) :
    hessian D.energy x u u = ∑ i, (2 * D.multiplier i u * D.first x u i +
      D.multiplier i x * D.second x u i) := by
  rw [← line D.smooth.contDiffAt]
  rw [show deriv (fun r : ℝ => D.energy (x + r • u)) = _ from
    funext fun t => (D.linear x u t).deriv]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  have dd : HasDerivAt (fun r : ℝ => D.first (x + r • u) u i) (D.second x u i) 0 := by
    have hd := (derivative_covector (H := D.constraint i) (b := D.jet x)
      (D.regular i).contDiffAt (by simp) (D.jet.hasFDerivAt.comp_hasDerivAt 0
        (straight x u 0))).clm_apply (hasDerivAt_const (0 : ℝ) (D.jet u))
    rw [map_zero, add_zero] at hd
    exact hd
  have h := ((D.dc x u i 0).const_mul (D.multiplier i u)).fun_add
    (((D.multiplier i).hasFDerivAt.comp_hasDerivAt 0 (straight x u 0)).fun_mul dd)
  simp only [Function.comp_def, zero_smul, add_zero] at h
  convert h using 1
  ring

/-- Potential terms in (30). The lapse and shift enter through first
derivatives of the constraints. -/
theorem minkowski (x u : E) (flat : ∀ i, D.multiplier i x = if i = 0 then 1 else 0) :
    hessian D.energy x u u / 2 =
      D.second x u 0 / 2 + ∑ i, D.multiplier i u * D.first x u i := by
  rw [D.hessian_eq, Finset.sum_add_distrib]
  simp only [flat, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, mul_assoc, ← Finset.mul_sum]
  ring

/-- The integrand of (9). θ is π·dγ + p·dq on the canonical chart. -/
def bulk (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x v : E) := θ x v - D.energy x

/-- The straight-family second variation of the bulk at a static
background, including the canonical kinetic term of (30). -/
theorem quadratic (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x u v : E)
    (flat : ∀ i, D.multiplier i x = if i = 0 then 1 else 0) :
    deriv (deriv (fun r : ℝ => D.bulk θ (x + r • u) (r • v))) 0 / 2 =
      θ u v - D.second x u 0 / 2 - ∑ i, D.multiplier i u * D.first x u i := by
  let f := fun r : ℝ => D.energy (x + r • u)
  have d (r : ℝ) : HasDerivAt (fun t : ℝ => D.bulk θ (x + t • u) (t • v))
      (θ x v + 2 * r * θ u v - deriv f r) r := by
    have hd : HasDerivAt f (deriv f r) r := (D.linear x u r).differentiableAt.hasDerivAt
    unfold bulk
    refine HasDerivAt.fun_sub ?_ hd
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    convert (hasDerivAt_id' r).fun_mul ((hasDerivAt_const r (θ x v)).fun_add
      ((hasDerivAt_id' r).mul_const (θ u v))) using 1
    ring
  have df : DifferentiableAt ℝ (deriv f) 0 := by
    have cf : ContDiff ℝ 2 f := D.smooth.comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
    have cf' : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (by
      convert cf using 1
      norm_num)
    exact cf'.differentiable one_ne_zero _
  rw [show deriv (fun r : ℝ => D.bulk θ (x + r • u) (r • v)) = _ from
    funext fun r => (d r).deriv]
  have dd := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (θ u v)).const_add (θ x v)
  rw [(dd.fun_sub df.hasDerivAt).deriv]
  unfold f
  rw [line D.smooth.contDiffAt]
  linarith only [D.minkowski x u flat]


/-- Connect the density calculation directly to the matrices extracted
in (87). The maps in F insert the sector into the pointwise jet space. -/
theorem sector_bulk {M C B : Type} [Fintype M] [Fintype C] [Fintype B]
    [DecidableEq M] [DecidableEq C] [DecidableEq B] (F : Frame E M C B)
    (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x v : E) (h q π p)
    (flat : ∀ i, D.multiplier i x = if i = 0 then 1 else 0) :
    let u := F.lift h q π p
    let G := hessian D.energy x
    deriv (deriv (fun r : ℝ => D.bulk θ (x + r • u) (r • v))) 0 / 2 =
      θ u v - ((F.even G).energy h q π p + (F.odd G).energy h q π p) := by
  dsimp only
  rw [D.quadratic θ x _ v flat, F.quadratic _ (symmetric D.smooth.contDiffAt),
    D.minkowski x _ flat]
  ring

/-- In the homogeneous density, (25) follows from stationarity of the
total fixed Hamiltonian. The implicit-function argument supplies the
curve and the envelope formula removes its momentum derivative. -/
theorem stationarity {U : Type} [Fintype U] [DecidableEq U] (b z : E)
    (A : (U → ℝ) →ₗ[ℝ] E) (rest : ∀ u, fderiv ℝ D.energy b (A u) = 0)
    (hk : IsUnit (Frame.block (hessian D.energy b) A A).det)
    (p7 : ∀ π, Fixed D.energy b A.toContinuousLinearMap z π →
      Tendsto (fun V : ℝ => deriv (fun r : ℝ =>
        V * D.energy (b + r • z + A (π r))) 0) atTop (𝓝 0)) :
    fderiv ℝ D.energy b z = 0 := by
  obtain ⟨π,hπ⟩ := solve_velocity D.smooth.contDiffAt A rest hk z
  have fix : Fixed D.energy b A.toContinuousLinearMap z π := hπ
  have hd : deriv (fun r : ℝ => D.energy (b + r • z + A (π r))) 0 =
      fderiv ℝ D.energy b z := by
    simpa [fix.1] using (fixed_first D.smooth.contDiffAt fix).self_of_nhds
  have ht := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (p7 π fix)
  rw [zero_mul] at ht
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ht
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with V hv
  rw [deriv_const_mul_field, hd, inv_mul_cancel_left₀ hv]

end ADM
end FormalizingStuff.CaldeiraLeggettGravity
