module

public import FormalizingStuff.CaldeiraLeggettGravity.Transport
public import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # The canonical graph in a homogeneous spin frame, Appendix B.2

In a frame with dual metric and momentum bases, the environmental
coordinates may initially mix with the metric under time reversal.
Average a section of the metric projection over the involution and
transform the dual variables as in (B11)–(B12). The change in a pure
environmental direction is an original metric momentum. Thus (26)
can be used on the original environment, before this change of section.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℝ} {b : E} {T : E →ₗ[ℝ] E} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    {ε : ℝ} {t₀ t₁ : ℝ}

/-- The signed one-form identity moves an involution across the pairing.
This applies to the one-form itself, before antisymmetrization. -/
theorem AffineSymmetry.time_pair (symm : AffineSymmetry H θ T (-1) t₀ t₁)
    (times : t₀ < t₁) (hc : Continuous H) (sq : ∀ x, T (T x) = x) (x y : E) :
    θ (T x) y = -θ x (T y) := by
  have e := symm.signed times hc x (T y)
  rw [sq, neg_one_mul] at e
  exact neg_eq_iff_eq_neg.mp e

namespace Frame
variable {M B : Type} [Fintype M] [Fintype B] (F : Frame E M M B)

/-- A dual pair of homogeneous metric bases. No choice of inner product
on the energy space or definiteness of its Hessian is involved. -/
def CanonicalPairing (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : Prop :=
  ∀ h q π p u y w z, θ (F.lift h q π p) (F.lift u y w z) = π ⬝ᵥ u + p ⬝ᵥ y

/-- Only the metric component of the transformed point is prescribed.
The other three outputs can initially depend on all four inputs. -/
def MetricAction (T : E →ₗ[ℝ] E) (ε : ℝ) : Prop :=
  ∀ h q π p, ∃ y w z, T (F.lift h q π p) = F.lift (ε • h) y w z

/-- Insertion of the new coordinates into the old ones, inverse to
(q, π) ↦ (q − Lh, π + Lᵀp) in (B12). -/
def shear (L : Matrix B M ℝ) : Frame E M M B where
  metric := F.metric + F.position.comp L.mulVecLin
  position := F.position
  momentum := F.momentum
  impulse := F.impulse - F.momentum.comp Lᵀ.mulVecLin

theorem shear_lift (L : Matrix B M ℝ) (h q π p) :
    (F.shear L).lift h q π p = F.lift h (q + L *ᵥ h) (π - Lᵀ *ᵥ p) p := by
  simp only [shear, lift, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, mulVecLin_apply, map_add, map_sub]
  abel

theorem shear_bath (L : Matrix B M ℝ) (q p) :
    (F.shear L).bath q p = F.bath q p - F.momentum (Lᵀ *ᵥ p) := by
  simp only [shear, bath, LinearMap.sub_apply, LinearMap.comp_apply, mulVecLin_apply]
  abel

theorem shear_canonical (L : Matrix B M ℝ) (can : F.CanonicalPairing θ) :
    (F.shear L).CanonicalPairing θ := by
  intro h q π p u y w z
  unfold CanonicalPairing at can
  rw [shear_lift, shear_lift, can, sub_dotProduct, dotProduct_add,
    dotProduct_comm (Lᵀ *ᵥ p), dotProduct_transpose_mulVec]
  abel

theorem shear_action (L : Matrix B M ℝ) (act : F.MetricAction T ε) :
    (F.shear L).MetricAction T ε := by
  intro h q π p
  obtain ⟨y,w,z,e⟩ := act h (q + L *ᵥ h) (π - Lᵀ *ᵥ p) p
  refine ⟨y - L *ᵥ (ε • h), w + Lᵀ *ᵥ z, z, ?_⟩
  rw [shear_lift, e, shear_lift, sub_add_cancel, add_sub_cancel_right]

theorem canonical_bath (can : F.CanonicalPairing θ) (q p u v) :
    θ (F.bath q p) (F.bath u v) = p ⬝ᵥ u := by
  simpa [bath, lift] using can 0 q 0 p 0 u 0 v

variable [DecidableEq B]

/-- Bath coordinates read by contraction with the canonical potential. -/
def readQ (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] B → ℝ :=
  LinearMap.pi fun i => θ (F.lift 0 0 0 (Pi.single i 1))

def readP (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] B → ℝ :=
  LinearMap.pi fun i => θ.flip (F.lift 0 (Pi.single i 1) 0 0)

theorem readQ_lift (can : F.CanonicalPairing θ) (h q π p) :
    F.readQ θ (F.lift h q π p) = q := by
  funext i
  unfold CanonicalPairing at can
  simp only [readQ, LinearMap.pi_apply, can, zero_dotProduct, zero_add, single_one_dotProduct]

theorem readP_lift (can : F.CanonicalPairing θ) (h q π p) :
    F.readP θ (F.lift h q π p) = p := by
  funext i
  unfold CanonicalPairing at can
  simp only [readP, LinearMap.pi_apply, LinearMap.flip_apply, can, dotProduct_zero,
    zero_add, dotProduct_single_one]

variable [DecidableEq M]

/-- The off-diagonal action on a pure metric insertion can only have a
bath *coordinate* component. Both momentum components vanish by testing
against arbitrary coordinate increments. -/
theorem metric_graph (can : F.CanonicalPairing θ) (act : F.MetricAction T ε)
    (pair : ∀ x y, θ (T x) y = -θ x (T y)) :
    ∃ C : Matrix B M ℝ, ∀ h, T (F.metric h) = F.metric (ε • h) + F.position (C *ᵥ h) := by
  let C := LinearMap.toMatrix' ((F.readQ θ).comp (T.comp F.metric))
  refine ⟨C, fun h => ?_⟩
  obtain ⟨y,w,z,e⟩ := act h 0 0 0
  have test (u v) : w ⬝ᵥ u + z ⬝ᵥ v = 0 := by
    obtain ⟨a,d,f,eq⟩ := act u v 0 0
    have hg := pair (F.lift h 0 0 0) (F.lift u v 0 0)
    unfold CanonicalPairing at can
    rw [e, eq, can, can] at hg
    simpa only [zero_dotProduct, add_zero, neg_zero] using hg
  have hw : w = 0 := dotProduct_eq_zero w fun u => by simpa using test u 0
  have hz : z = 0 := dotProduct_eq_zero z fun v => by simpa using test 0 v
  have hm : F.metric h = F.lift h 0 0 0 := by simp [lift]
  have cy : C *ᵥ h = y := by
    unfold C
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply,
      LinearMap.comp_apply, hm, e, F.readQ_lift can]
  rw [cy, hm, e, hw, hz]
  simp [lift]

/-- Average the metric section over time reversal. This is the order-two
case of (B11) inside a spin block, where the metric has parity ε. -/
theorem invariant_section (can : F.CanonicalPairing θ) (act : F.MetricAction T ε)
    (pair : ∀ x y, θ (T x) y = -θ x (T y))
    (sq : ∀ x, T (T x) = x) (sign : ε = 1 ∨ ε = -1) :
    ∃ L : Matrix B M ℝ, ∀ h, T ((F.shear L).metric h) = (F.shear L).metric (ε • h) := by
  obtain ⟨C,graph⟩ := F.metric_graph can act pair
  let L := (ε / 2) • C
  have avg (h) : (F.shear L).metric h =
      (1 / 2 : ℝ) • (F.metric h + ε • T (F.metric h)) := by
    change F.metric h + F.position (((ε / 2) • C) *ᵥ h) = _
    rw [Matrix.smul_mulVec, map_smul F.position, graph, map_smul F.metric]
    rcases sign with rfl | rfl <;> module
  refine ⟨L, fun h => ?_⟩
  rw [map_smul (F.shear L).metric, avg]
  simp only [map_smul, map_add, sq]
  rcases sign with rfl | rfl <;> module

omit [DecidableEq M] [DecidableEq B] in
/-- The transformation of a pure metric momentum is forced already
in the original frame, independently of the choice of section. -/
theorem time_momentum (can : F.CanonicalPairing θ) (act : F.MetricAction T ε)
    (pair : ∀ x y, θ (T x) y = -θ x (T y)) (π) :
    T (F.momentum π) = F.momentum (-ε • π) := by
  unfold CanonicalPairing at can
  obtain ⟨y,w,z,e⟩ := act 0 0 π 0
  have test (u v) : w ⬝ᵥ u + z ⬝ᵥ v = -(π ⬝ᵥ (ε • u)) := by
    obtain ⟨a,d,f,eq⟩ := act u v 0 0
    have hg := pair (F.lift 0 0 π 0) (F.lift u v 0 0)
    rw [e, eq, can, can] at hg
    simpa only [zero_dotProduct, add_zero] using hg
  have hw : w = -ε • π := by
    apply dotProduct_eq
    intro u
    simpa only [dotProduct_zero, add_zero, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, neg_mul] using test u 0
  have hz : z = 0 := dotProduct_eq_zero z fun v => by simpa using test 0 v
  have hy : y = 0 := by
    apply dotProduct_eq_zero
    intro v
    obtain ⟨a,d,f,eq⟩ := act 0 0 0 v
    have hg := pair (F.lift 0 0 0 v) (F.lift 0 0 π 0)
    rw [eq, e, can, can] at hg
    simpa [dotProduct_comm v y] using hg.symm
  simpa [lift, hy, hw, hz] using e

omit [DecidableEq M] [DecidableEq B] in
/-- With an invariant metric section, a bath direction cannot acquire
any metric momentum. Test the signed potential against that section. -/
theorem invariant_bath (can : F.CanonicalPairing θ) (act : F.MetricAction T ε)
    (pair : ∀ x y, θ (T x) y = -θ x (T y))
    (hm : ∀ h, T (F.metric h) = F.metric (ε • h)) (q p) :
    ∃ y z, T (F.bath q p) = F.bath y z := by
  unfold CanonicalPairing at can
  obtain ⟨y,w,z,e⟩ := act 0 q 0 p
  have hw : w = 0 := by
    apply dotProduct_eq_zero
    intro u
    have eq : T (F.lift u 0 0 0) = F.lift (ε • u) 0 0 0 := by simp [lift, hm]
    have hg := pair (F.lift 0 q 0 p) (F.lift u 0 0 0)
    rw [e, eq, can, can] at hg
    simpa using hg
  exact ⟨y,z, by simpa [lift, bath, hw] using e⟩

omit [DecidableEq M] in
/-- Recover all four linear bath blocks from the ambient transformation.
No particular matrix representation of time reversal is required. -/
theorem bath_blocks (can : F.CanonicalPairing θ)
    (pres : ∀ q p, ∃ y z, T (F.bath q p) = F.bath y z) :
    ∃ a l n d : Matrix B B ℝ, ∀ q p,
      T (F.bath q p) = F.bath (a *ᵥ q + l *ᵥ p) (n *ᵥ q + d *ᵥ p) := by
  let Q := (F.readQ θ).comp T
  let P := (F.readP θ).comp T
  refine ⟨LinearMap.toMatrix' (Q.comp F.position), LinearMap.toMatrix' (Q.comp F.impulse),
    LinearMap.toMatrix' (P.comp F.position), LinearMap.toMatrix' (P.comp F.impulse), ?_⟩
  intro q p
  obtain ⟨y,z,e⟩ := pres q p
  have eq : T (F.bath q p) = F.lift 0 y 0 z := by simpa [lift, bath] using e
  have hq : Q (F.bath q p) = y := by
    change F.readQ θ (T (F.bath q p)) = y
    rw [eq, F.readQ_lift can]
  have hp : P (F.bath q p) = z := by
    change F.readP θ (T (F.bath q p)) = z
    rw [eq, F.readP_lift can]
  simp only [LinearMap.toMatrix'_mulVec]
  change T (F.bath q p) = F.bath (Q (F.position q) + Q (F.impulse p))
    (P (F.position q) + P (F.impulse p))
  rw [← map_add Q, ← map_add P]
  exact e.trans (congrArg₂ F.bath hq.symm hp.symm)

end Frame

variable {U : Type} [Fintype U] {A : (U → ℝ) →ₗ[ℝ] E} {env : Submodule ℝ E}

/-- Rebase a fixed-velocity branch by a linear momentum correction.
The entire history in the original variables agrees for every parameter,
so we need no interchange of a volume limit with differentiation. -/
theorem HomogeneousStability.rebase (p8 : HomogeneousStability H b A env)
    {z : E} (hz : z ∈ env) (hn : z ≠ 0) (u : U → ℝ) (π : ℝ → U → ℝ)
    (fix : Fixed H b A.toContinuousLinearMap (z - A u) π) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun V : ℝ =>
      V⁻¹ * deriv (deriv (fun r : ℝ => V * H (b + r • (z - A u) + A (π r)))) 0)
      atTop (𝓝 L) := by
  let ρ := fun r : ℝ => π r - r • u
  have path (r : ℝ) : b + r • z + A (ρ r) = b + r • (z - A u) + A (π r) := by
    simp only [ρ, map_sub, map_smul, smul_sub]
    abel
  have fixed : Fixed H b A.toContinuousLinearMap z ρ := by
    refine ⟨by simp [ρ, fix.1], ?_, ?_⟩
    · have cs : ContDiffAt ℝ 1 (fun r : ℝ => r • u) 0 := contDiffAt_id.smul_const u
      exact fix.2.1.sub cs
    · filter_upwards [fix.2.2] with r hr
      intro v
      change fderiv ℝ H (b + r • z + A (ρ r)) (A v) = 0
      rw [path]
      exact hr v
  simpa only [path] using p8 z hz hn ρ fixed

namespace Frame
variable {M B : Type} [Fintype M] [Fintype B] (F : Frame E M M B)

/-- If the metric momentum in a spin spans the projected momenta,
the bath in that spin contains no nonzero pure gravitational momentum.
This also applies before the parity exchange. -/
theorem bath_disjoint (can : F.CanonicalPairing θ)
    {z : E} (hz : z ∈ LinearMap.range (F.position.coprod F.impulse))
    (hm : z ∈ LinearMap.range F.momentum) : z = 0 := by
  obtain ⟨⟨q,p⟩,e⟩ := hz
  obtain ⟨π,eq⟩ := hm
  have he : F.lift 0 q 0 p = F.lift 0 0 π 0 := by
    change F.position q + F.impulse p = z at e
    simpa [lift] using e.trans eq.symm
  have zero : π = 0 := by
    apply dotProduct_eq_zero
    intro u
    have h := congrArg (fun y => θ y (F.lift u 0 0 0)) he
    unfold CanonicalPairing at can
    simpa [can] using h.symm
  rw [← eq, zero, map_zero]

/-- In a projected chart the environmental columns need only belong
to the original environment modulo metric momenta. Rebase the branch
before applying (26) and use the spin to rule out a zero test. -/
theorem projected_stability (can : F.CanonicalPairing θ)
    (p8 : HomogeneousStability H b A env)
    (bathEnv : ∀ q p, F.bath q p ∈ env ⊔ LinearMap.range A)
    (intersection : ∀ z ∈ LinearMap.range (F.position.coprod F.impulse),
      z ∈ LinearMap.range A → z ∈ LinearMap.range F.momentum) :
    HomogeneousStability H b A (LinearMap.range (F.position.coprod F.impulse)) := by
  intro z hz hn
  obtain ⟨⟨q,p⟩,e⟩ := hz
  change F.bath q p = z at e
  have mem : z ∈ env ⊔ LinearMap.range A := by rw [← e]; exact bathEnv q p
  obtain ⟨y,hy,_,⟨u,rfl⟩,he⟩ := Submodule.mem_sup.mp mem
  have nz : y ≠ 0 := by
    intro h
    have hm : z ∈ LinearMap.range A := ⟨u, by simpa [h] using he⟩
    have hb : z ∈ LinearMap.range (F.position.coprod F.impulse) := ⟨(q,p),e⟩
    exact hn (F.bath_disjoint can hb (intersection z hb hm))
  have path : z = y - A (-u) := by rw [map_neg, sub_neg_eq_add, he]
  rw [path]
  exact p8.rebase hy nz (-u)

/-- The graph can have a metric momentum component even if the original
bath has none. Equip precisely the graph with the transported P8 test. -/
theorem shear_stability (L : Matrix B M ℝ) (can : F.CanonicalPairing θ)
    (p8 : HomogeneousStability H b A env) (bathEnv : ∀ q p, F.bath q p ∈ env)
    (incl : ∀ π, ∃ u, A u = F.momentum π) :
    HomogeneousStability H b A
      (LinearMap.range ((F.shear L).position.coprod (F.shear L).impulse)) := by
  rintro z ⟨⟨q,p⟩, hz⟩ hn
  change (F.shear L).bath q p = z at hz
  have nz : F.bath q p ≠ 0 := by
    intro he
    obtain ⟨hq,hp⟩ := F.bath_injective (F.canonical_bath can) q p he
    exact hn (by rw [← hz, hq, hp]; simp [bath])
  obtain ⟨u,hu⟩ := incl (Lᵀ *ᵥ p)
  have he : z = F.bath q p - A u := by rw [← hz, shear_bath, hu]
  rw [he]
  exact p8.rebase (bathEnv q p) nz u

variable [DecidableEq U] [DecidableEq B] [CompleteSpace E]
    {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G]
    {μ : Measure G} [IsInvInvariant μ]

attribute [local instance] MomentumFrames.finite MomentumFrames.dec

/-- Homogeneous reduction from a raw dual spin frame. The original
environment is the one in (26). No preservation of that subspace by T,
bath blocks, or time laws for the individual insertions are inputs.
The resulting frame also satisfies the two-form premise of
`Connected.dynamics` for the very same canonical potential. -/
theorem reduction_of_metric_action (R : MomentumFrames μ H b A) (i : R.I)
    (F : Frame E (R.C i) (R.C i) B)
    (smooth : ContDiffAt ℝ 2 H b) (hc : Continuous H)
    (rest : ∀ u, fderiv ℝ H b (A u) = 0)
    (p8 : HomogeneousStability H b A env) (p9 : R.P9)
    (mom : F.momentum = R.J i) (bathEnv : ∀ q p, F.bath q p ∈ env ⊔ LinearMap.range A)
    (inside : ∀ q p π, (R.spin i).proj (F.bath q p + F.momentum π) = F.bath q p + F.momentum π)
    (times : t₀ < t₁) (symm : AffineSymmetry H θ T (-1) t₀ t₁)
    (bg : T b = b) (sq : ∀ x, T (T x) = x) (sign : ε = 1 ∨ ε = -1)
    (can : F.CanonicalPairing θ) (act : F.MetricAction T ε) :
    ∃ (L : Matrix B (R.C i) ℝ) (X : Exchange B),
      ((F.shear L).exchange X).Connected H b T ε 1 ∧
      ((F.shear L).exchange X).Symplectic 1 θ := by
  have pair := symm.time_pair times hc sq
  obtain ⟨L,hm⟩ := F.invariant_section can act pair sq sign
  let Y := F.shear L
  have cy : Y.CanonicalPairing θ := F.shear_canonical L can
  have ay : Y.MetricAction T ε := F.shear_action L act
  have hπ := Y.time_momentum cy ay pair
  obtain ⟨a,l,n,d,blocks⟩ := Y.bath_blocks cy (Y.invariant_bath cy ay pair hm)
  have incl : ∀ π, ∃ u, A u = F.momentum π := by rw [mom]; exact R.includeπ i
  have raw : HomogeneousStability H b A (LinearMap.range (F.position.coprod F.impulse)) := by
    apply F.projected_stability can p8 bathEnv
    rintro z ⟨⟨q,p⟩,e⟩ ⟨u,hu⟩
    change F.bath q p = z at e
    have fix : (R.spin i).proj z = z := by
      rw [← e]
      simpa using inside q p 0
    obtain ⟨v,hv⟩ := R.span i u
    rw [hu, fix] at hv
    exact ⟨v, by rw [mom, ← hv]⟩
  have stable := F.shear_stability L can raw (fun q p => ⟨(q,p),rfl⟩) incl
  have mem (q p) : Y.bath q p ∈ LinearMap.range (Y.position.coprod Y.impulse) :=
    ⟨(q,p), rfl⟩
  have spin (q p π) :
      (R.spin i).proj (Y.bath q p + Y.momentum π) = Y.bath q p + Y.momentum π := by
    have e : Y.bath q p + Y.momentum π = F.bath q p + F.momentum (π - Lᵀ *ᵥ p) := by
      change (F.shear L).bath q p + F.momentum π = _
      rw [shear_bath, map_sub]
      abel
    rw [e]
    exact inside _ _ _
  obtain ⟨X,result⟩ := homogeneous_reduction R i Y 1 smooth hc rest stable p9 mom mem spin
    times symm bg sq sign hm hπ (Y.canonical_bath cy) a l n d blocks
  refine ⟨L,X,result, Y.exchange_symplectic 1 θ X ?_⟩
  intro h q π p u y w z
  rw [one_mulVec]
  exact cy h q π p u y w z

end Frame
end FormalizingStuff.CaldeiraLeggettGravity
