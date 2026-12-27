module

public import FormalizingStuff.CaldeiraLeggettGravity.HomogeneousADM
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-! # Constructing the homogeneous spin chart from the unsplit variables

Restrict the original canonical potential to the image of the character
projection on the zero-multiplier slice. The two pure subspaces are in
perfect duality, even if the projection is not orthogonal for any of the
given norms. Extend the projected metric momenta to a basis of the pure
momenta and use the dual basis for the configurations. A bath vector may
acquire gravitational momentum in this construction.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

namespace ADM
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {D : ADM E J}
    {U N : Type} [Fintype U] [Fintype N]
    {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {W : Frame E U U N}

/-- The original canonical variables of (9) on constant fields.
The jet map records the canonical data and the four multipliers are
separate. No spin coordinates or transformation laws are part of this
description. -/
structure CanonicalChart (D : ADM E J) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (W : Frame E U U N) : Prop where
  pairing : W.CanonicalPairing θ
  span : ∀ x, ∃ h q π p, D.jet x = D.jet (W.lift h q π p)
  slice : ∀ h q π p j, D.multiplier j (W.lift h q π p) = 0
  separate : ∀ x, D.jet x = 0 → (∀ j, D.multiplier j x = 0) → x = 0
  vertical : ∀ x, D.jet x = 0 → ∀ u, θ x u = 0 ∧ θ u x = 0

/-- Fixed pure configurations for θ, or fixed pure momenta for θ.flip. -/
def pureSlice (D : ADM E J) (P : E →ₗ[ℝ] E) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    Submodule ℝ E where
  carrier := {x | P x = x ∧ (∀ j, D.multiplier j x = 0) ∧ ∀ u, θ x u = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [map_add, hx.1, hy.1], fun j => by rw [map_add, hx.2.1, hy.2.1, add_zero],
      fun u => by rw [map_add, LinearMap.add_apply, hx.2.2, hy.2.2, add_zero]⟩
  smul_mem' := by
    intro r x hx
    exact ⟨by rw [map_smul, hx.1], fun j => by rw [map_smul, hx.2.1, smul_zero],
      fun u => by rw [map_smul, LinearMap.smul_apply, hx.2.2, smul_zero]⟩

namespace CanonicalChart
variable (c : D.CanonicalChart θ W)
include c

theorem pair_congr {x y : E} (e : D.jet x = D.jet y) (u : E) :
    θ x u = θ y u ∧ θ u x = θ u y := by
  have h := c.vertical (x - y) (by rw [map_sub, e, sub_self]) u
  simpa only [map_sub, LinearMap.sub_apply, sub_eq_zero] using h

/-- The canonical jets are detected jointly by the two arguments of θ. -/
theorem jet_zero {x : E} : D.jet x = 0 ↔ ∀ u, θ x u = 0 ∧ θ u x = 0 := by
  refine ⟨c.vertical x, fun hz => ?_⟩
  obtain ⟨h,q,π,p,e⟩ := c.span x
  have test (u y w z) : π ⬝ᵥ u + p ⬝ᵥ y = 0 ∧ w ⬝ᵥ h + z ⬝ᵥ q = 0 := by
    have d := c.pair_congr e (W.lift u y w z)
    rw [c.pairing h q π p u y w z, c.pairing u y w z h q π p] at d
    exact ⟨d.1.symm.trans (hz _).1, d.2.symm.trans (hz _).2⟩
  have hh : h = 0 := dotProduct_eq_zero h fun w => by
    rw [dotProduct_comm]
    simpa using (test 0 0 w 0).2
  have hq : q = 0 := dotProduct_eq_zero q fun z => by
    rw [dotProduct_comm]
    simpa using (test 0 0 0 z).2
  have hπ : π = 0 := dotProduct_eq_zero π fun u => by simpa using (test u 0 0 0).1
  have hp : p = 0 := dotProduct_eq_zero p fun y => by simpa using (test 0 y 0 0).1
  rw [e, hh, hq, hπ, hp]
  simp [Frame.lift]

theorem pure_config (h q) (u : E) : θ (W.lift h q 0 0) u = 0 := by
  obtain ⟨a,y,v,z,e⟩ := c.span u
  rw [(c.pair_congr e _).2, c.pairing h q 0 0 a y v z, zero_dotProduct, zero_dotProduct,
    zero_add]

theorem pure_momentum (π p) (u : E) : θ u (W.lift 0 0 π p) = 0 := by
  obtain ⟨a,y,v,z,e⟩ := c.span u
  rw [(c.pair_congr e _).1, c.pairing a y v z 0 0 π p, dotProduct_zero, dotProduct_zero,
    zero_add]

variable {P : E →ₗ[ℝ] E}

/-- Decomposition of every projected jet. Only a fixed zero-multiplier
representative is required, so P may act nontrivially on multipliers. -/
theorem projected_split (idem : ∀ x, P (P x) = P x)
    (pres : ∀ x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j (P x) = 0)
    (adj : ∀ x y, θ (P x) y = θ x (P y)) (x : E) :
    ∃ (y : D.pureSlice P θ) (z : D.pureSlice P θ.flip),
      D.jet (P x) = D.jet ((y : E) + (z : E)) := by
  obtain ⟨h,q,π,p,e⟩ := c.span x
  let a := W.lift h q 0 0
  let d := W.lift 0 0 π p
  have add : a + d = W.lift h q π p := by simp [a, d, Frame.lift, add_assoc]
  have qa : P a ∈ D.pureSlice P θ :=
    ⟨idem a, pres a (c.slice h q 0 0), fun u => (adj a u).trans (c.pure_config h q _)⟩
  have pd : P d ∈ D.pureSlice P θ.flip :=
    ⟨idem d, pres d (c.slice 0 0 π p), fun u => (adj u d).symm.trans (c.pure_momentum π p _)⟩
  refine ⟨⟨P a, qa⟩, ⟨P d, pd⟩, ?_⟩
  change D.jet (P x) = D.jet (P a + P d)
  rw [← map_add P, add]
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub P]
  apply c.jet_zero.mpr
  intro u
  rw [adj, ← adj u]
  have zero := c.vertical (x - W.lift h q π p) (by rw [map_sub, e, sub_self])
  exact zero (P u)

variable [FiniteDimensional ℝ E]

/-- Restricting to the two pure subspaces removes precisely the
multiplier degeneracy of the pairing. -/
theorem perfect (adj : ∀ x y, θ (P x) y = θ x (P y))
    (split : ∀ x, ∃ (y : D.pureSlice P θ) (z : D.pureSlice P θ.flip),
      D.jet (P x) = D.jet ((y : E) + (z : E))) :
    (θ.compl₁₂ (D.pureSlice P θ.flip).subtype (D.pureSlice P θ).subtype).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    apply c.separate _ _ p.property.2.1
    apply c.jet_zero.mpr
    intro u
    obtain ⟨y,z,e⟩ := split u
    have py : θ (p : E) y = 0 := LinearMap.congr_fun hp y
    have pz : θ (p : E) z = 0 := z.property.2.2 p
    have h : θ (p : E) u = θ (p : E) (P u) := by
      rw [← adj, p.property.1]
    refine ⟨?_, p.property.2.2 u⟩
    rw [h, (c.pair_congr e p).2, map_add, py, pz, add_zero]
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    apply Subtype.ext
    apply c.separate _ _ q.property.2.1
    apply c.jet_zero.mpr
    intro u
    obtain ⟨y,z,e⟩ := split u
    have yq : θ (y : E) q = 0 := y.property.2.2 q
    have zq : θ (z : E) q = 0 := LinearMap.congr_fun hq z
    have h : θ u (q : E) = θ (P u) (q : E) := by
      rw [adj, q.property.1]
    refine ⟨q.property.2.2 u, ?_⟩
    rw [h, (c.pair_congr e q).1, map_add, LinearMap.add_apply, yq, zq, add_zero]

end CanonicalChart

private theorem extend_momenta {M Y : Type} [AddCommGroup Y] [Module ℝ Y]
    [FiniteDimensional ℝ Y] (j : (M → ℝ) →ₗ[ℝ] Y) (inj : Function.Injective j) :
    ∃ (n : ℕ) (e : ((M → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] Y), ∀ π, e (π,0) = j π := by
  obtain ⟨K,hK⟩ := (LinearMap.range j).exists_isCompl
  let k := (Module.finBasis ℝ K).equivFun.symm
  let e := ((LinearEquiv.ofInjective j inj).prodCongr k).trans
    ((LinearMap.range j).prodEquivOfIsCompl K hK)
  refine ⟨Module.finrank ℝ K, e, fun π => ?_⟩
  change j π + (k 0 : Y) = j π
  rw [map_zero, Submodule.coe_zero, add_zero]

private theorem dual_coordinates {M B Y Z : Type} [Fintype M] [DecidableEq M]
    [Fintype B] [DecidableEq B] [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (l : Y →ₗ[ℝ] Z →ₗ[ℝ] ℝ) [l.IsPerfPair] (e : ((M → ℝ) × (B → ℝ)) ≃ₗ[ℝ] Y) :
    ∃ f : ((M → ℝ) × (B → ℝ)) ≃ₗ[ℝ] Z, ∀ h q π p, l (e (π,p)) (f (h,q)) = π ⬝ᵥ h + p ⬝ᵥ q := by
  let dot := ((dotProductEquiv ℝ M).prodCongr (dotProductEquiv ℝ B)).trans
    (Module.dualProdDualEquivDual ℝ (M → ℝ) (B → ℝ))
  refine ⟨(dot.trans e.dualMap.symm).trans l.flip.toPerfPair.symm, ?_⟩
  intro h q π p
  change l (e (π,p)) (l.flip.toPerfPair.symm (e.dualMap.symm (dot (h,q)))) = _
  rw [l.apply_toPerfPair_flip, ← LinearEquiv.dualMap_apply, LinearEquiv.apply_symm_apply]
  change h ⬝ᵥ π + q ⬝ᵥ p = _
  rw [dotProduct_comm h, dotProduct_comm q]

namespace CanonicalChart
variable [FiniteDimensional ℝ E] {P : E →ₗ[ℝ] E} (c : D.CanonicalChart θ W)
include c

/-- Extend just the gravitational momentum basis of the spin. The
number of bath pairs is the dimension of a complement and may be zero. -/
theorem spin_frame {M : Type} [Fintype M] [DecidableEq M]
    (idem : ∀ x, P (P x) = P x)
    (pres : ∀ x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j (P x) = 0)
    (adj : ∀ x y, θ (P x) y = θ x (P y))
    (j : (M → ℝ) →ₗ[ℝ] E) (inj : Function.Injective j)
    (inside : ∀ π, P (j π) = j π) (incl : ∀ π, ∃ u, W.momentum u = j π) :
    ∃ (n : ℕ) (F : Frame E M M (Fin n)), F.momentum = j ∧ F.CanonicalPairing θ ∧
      (∀ h q π p, P (F.lift h q π p) = F.lift h q π p) ∧
      (∀ h q π p k, D.multiplier k (F.lift h q π p) = 0) ∧
      (∀ x, ∃ h q π p, D.jet (P x) = D.jet (F.lift h q π p)) := by
  let Q := D.pureSlice P θ
  let Y := D.pureSlice P θ.flip
  have split := c.projected_split idem pres adj
  have mem (π) : j π ∈ Y := by
    obtain ⟨u,hu⟩ := incl π
    have e : j π = W.lift 0 0 u 0 := by simp [Frame.lift, hu]
    refine ⟨inside π, ?_, ?_⟩
    · rw [e]
      exact c.slice _ _ _ _
    · rw [e]
      exact c.pure_momentum u 0
  let Jm := LinearMap.codRestrict Y j mem
  have ji : Function.Injective Jm := fun _ _ h => inj (congrArg Y.subtype h)
  obtain ⟨n,e,em⟩ := extend_momenta Jm ji
  let l := θ.compl₁₂ Y.subtype Q.subtype
  let _ : l.IsPerfPair := c.perfect adj split
  obtain ⟨f,dual⟩ := dual_coordinates l e
  let a := Q.subtype.comp f.toLinearMap
  let d := Y.subtype.comp e.toLinearMap
  let left := LinearMap.inl ℝ (M → ℝ) (Fin n → ℝ)
  let right := LinearMap.inr ℝ (M → ℝ) (Fin n → ℝ)
  let F : Frame E M M (Fin n) :=
    ⟨a.comp left, a.comp right, d.comp left, d.comp right⟩
  have lift (h q π p) : F.lift h q π p = (f (h,q) : E) + (e (π,p) : E) := by
    change a (h,0) + a (0,q) + d (π,0) + d (0,p) = a (h,q) + d (π,p)
    rw [add_assoc (a (h,0) + a (0,q)), ← map_add a, ← map_add d]
    simp
  refine ⟨n,F,?_,?_,?_,?_,?_⟩
  · apply LinearMap.ext
    intro π
    exact congrArg Y.subtype (em π)
  · intro h q π p u y w z
    have hq : θ (f (h,q) : E) ((f (u,y) : E) + (e (w,z) : E)) = 0 :=
      (f (h,q)).property.2.2 _
    have hp : θ (e (π,p) : E) (e (w,z) : E) = 0 := (e (w,z)).property.2.2 _
    rw [lift, lift, map_add θ, LinearMap.add_apply, hq, zero_add, map_add, hp, add_zero]
    exact dual u y π p
  · intro h q π p
    rw [lift, map_add, (f (h,q)).property.1, (e (π,p)).property.1]
  · intro h q π p k
    rw [lift, map_add, (f (h,q)).property.2.1, (e (π,p)).property.2.1, add_zero]
  · intro x
    obtain ⟨y,z,eq⟩ := split x
    obtain ⟨⟨h,q⟩,hy⟩ := f.surjective y
    obtain ⟨⟨π,p⟩,hz⟩ := e.surjective z
    exact ⟨h,q,π,p,by rw [lift, hy, hz, eq]⟩

omit [FiniteDimensional ℝ E] in
/-- An arbitrary complement to the gravitational momenta can mix the
two kinds of momenta. Its bath vectors still have vanishing original
metric coordinate, so this is precisely the freedom allowed by (26). -/
theorem bath_modulo {M B : Type} [Fintype M] [Fintype B] (F : Frame E M M B)
    (can : F.CanonicalPairing θ)
    (adj : ∀ x y, θ (P x) y = θ x (P y))
    (inside : ∀ h q π p, P (F.lift h q π p) = F.lift h q π p)
    (slice : ∀ h q π p j, D.multiplier j (F.lift h q π p) = 0)
    (span : ∀ u, ∃ v, P (W.momentum u) = F.momentum v) (q p) :
    F.bath q p ∈ LinearMap.range (W.position.coprod W.impulse) ⊔
      LinearMap.range W.momentum := by
  let z := F.lift 0 q 0 p
  obtain ⟨h,Q,π,I,e⟩ := c.span z
  have eq : z = W.lift h Q π I := by
    apply sub_eq_zero.mp
    apply c.separate
    · rw [map_sub, e, sub_self]
    · intro k
      rw [map_sub, slice 0 q 0 p, c.slice, sub_self]
  have zero : h = 0 := by
    apply dotProduct_eq_zero
    intro u
    obtain ⟨v,hv⟩ := span u
    have test : θ (W.momentum u) z = 0 := by
      have fix : P z = z := inside 0 q 0 p
      rw [← fix, ← adj, hv]
      simpa [z, Frame.lift] using can 0 0 v 0 0 q 0 p
    rw [eq] at test
    have id : θ (W.momentum u) (W.lift h Q π I) = u ⬝ᵥ h := by
      simpa [Frame.lift] using c.pairing 0 0 u 0 h Q π I
    rw [dotProduct_comm, ← id, test]
  have hz : F.bath q p = z := by simp [z, Frame.lift, Frame.bath]
  rw [hz, eq, zero]
  refine Submodule.mem_sup.mpr ⟨W.bath Q I, ⟨(Q,I),rfl⟩, W.momentum π, ⟨π,rfl⟩, ?_⟩
  rw [Frame.bath, Frame.lift, map_zero, zero_add, add_right_comm]

end CanonicalChart

private theorem momentum_injective {M : Type} [Fintype M] [DecidableEq M]
    (G : E →L[ℝ] E →L[ℝ] ℝ) (j : (M → ℝ) →ₗ[ℝ] E)
    (hk : IsUnit (Frame.block G j j).det) : Function.Injective j := by
  intro x y e
  apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hk)
  apply dotProduct_eq
  intro u
  rw [dotProduct_comm _ u, dotProduct_comm _ u, Frame.pairing, Frame.pairing, e]

variable [CompleteSpace E] [FiniteDimensional ℝ E] [DecidableEq U]
    {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G}
    [IsInvInvariant μ] {Ω : Type} [MeasurableSpace Ω]
    {b : E} {T : E →ₗ[ℝ] E} {ε t₀ t₁ : ℝ}

attribute [local instance] MomentumFrames.finite MomentumFrames.dec

/-- Canonical construction from the linearized constraints and the
affine action tests. The original momentum columns have zero multipliers,
so the constraint derivatives already give their static equation. -/
theorem homogeneous_from_canonical_of_tests (c : D.CanonicalChart θ W)
    (R : MomentumFrames μ D.energy b W.momentum) (i : R.I)
    (zero : ∀ x j, D.first b x j = 0)
    (p8 : HomogeneousStability D.energy b W.momentum (LinearMap.range (W.position.coprod W.impulse)))
    (p9 : R.P9)
    (idem : ∀ x, (R.spin i).proj ((R.spin i).proj x) = (R.spin i).proj x)
    (slice : ∀ g x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j ((R.spin i).ρ g x) = 0)
    (pres : ∀ x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j (T x) = 0)
    (comm : ∀ g x, T ((R.spin i).ρ g x) = (R.spin i).ρ g (T x))
    (metric : J →ₗ[ℝ] R.C i → ℝ)
    (dual : ∀ v x, θ (R.J i v) x = v ⬝ᵥ metric (D.jet x))
    (parity : ∀ x, metric (D.jet (T x)) = ε • metric (D.jet x))
    (rotation : (R.spin i).RotationAction θ)
    (times : t₀ < t₁) (symm : AffineSymmetry D.energy θ T (-1) t₀ t₁)
    (bg : T b = b) (sq : ∀ x, T (T x) = x) (sign : ε = 1 ∨ ε = -1) :
    ∃ (n : ℕ) (Y : Frame E (R.C i) (R.C i) (Fin n)),
      Y.momentum = R.J i ∧ Y.Connected D.energy b T ε 1 ∧ Y.Symplectic 1 θ ∧
      (∀ x j, (Y.readout θ).h j ((R.spin i).proj x) =
        metric (D.jet ((R.spin i).proj x)) j) ∧ Y.ProjectedLaw (R.spin i) θ := by
  have rest (u) : fderiv ℝ D.energy b (W.momentum u) = 0 := by
    have e (j) : D.multiplier j (W.momentum u) = 0 := by
      simpa [Frame.lift] using c.slice 0 0 u 0 j
    rw [D.first_energy]
    simp [e, zero]
  let P := (R.spin i).linearProjection
  have adj : ∀ x y, θ (P x) y = θ x (P y) :=
    (R.spin i).potential_adjoint D.smooth.continuous rotation
  have ps (x : E) (h : ∀ j, D.multiplier j x = 0) (k) : D.multiplier k (P x) = 0 := by
    change D.multiplier k ((R.spin i).proj x) = 0
    unfold Spin.proj project
    rw [← (D.multiplier k).integral_comp_comm ((R.spin i).integrable x)]
    simp only [map_smul, slice _ x h k, smul_zero, integral_zero]
  have inj := momentum_injective (hessian D.energy b) (R.J i) (p9 i)
  obtain ⟨n,F,mom,can,inside,onSlice,span⟩ := c.spin_frame (P := P)
    idem ps adj (R.J i) inj (R.inside i) (R.includeπ i)
  have bath := c.bath_modulo F can adj inside onSlice (by rw [mom]; exact R.span i)
  have vert (z : E) (hz : D.jet z = 0) (u) : θ u z = θ z u :=
    (c.vertical z hz u).2.trans (c.vertical z hz u).1.symm
  have read (h q π p) : metric (D.jet (F.lift h q π p)) = h := by
    apply dotProduct_eq
    intro v
    rw [dotProduct_comm _ v, dotProduct_comm h v, ← dual, ← mom]
    simpa [Frame.lift] using can 0 0 v 0 h q π p
  obtain ⟨L,X,reduction,form,measures,law⟩ := D.homogeneous_langevin_of_tests
    R i F zero rest p8 p9 mom bath inside span vert
    c.separate onSlice pres comm metric read parity rotation times symm bg sq sign can
  exact ⟨n,(F.shear L).exchange X,mom,reduction,form,measures,law⟩

/-- Starting with the original canonical fields, construct the spin
chart, then carry out the shear and parity exchange. P8 is tested only
on the original environment. The output uses a single set of canonical
variables and a single mode basis for all ambient trajectories. -/
theorem homogeneous_from_canonical (c : D.CanonicalChart θ W) (C : CellFamily Ω)
    (R : MomentumFrames μ D.energy b W.momentum) (i : R.I)
    (flat : ∀ j, D.multiplier j b = if j = 0 then 1 else 0)
    (rest : C.DirichletStationary D.energy θ b t₀ t₁)
    (multipliers : ∀ j : Fin 4, ∃ u, D.jet u = 0 ∧
      ∀ k, D.multiplier k u = if k = j then 1 else 0)
    (τ : Fin 4 → ℝ → E → E)
    (homogeneous : ∀ j, j ≠ 0 → ∀ᶠ r in 𝓝 (0 : ℝ), τ j r b = b)
    (generates : ∀ j, j ≠ 0 → ∀ u, D.first b u j =
      θ u (deriv (fun r => τ j r b) 0) - θ (deriv (fun r => τ j r b) 0) u)
    (p8 : C.Stable D.energy b W.momentum (LinearMap.range (W.position.coprod W.impulse)))
    (p9 : R.P9)
    (idem : ∀ x, (R.spin i).proj ((R.spin i).proj x) = (R.spin i).proj x)
    (slice : ∀ g x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j ((R.spin i).ρ g x) = 0)
    (pres : ∀ x, (∀ j, D.multiplier j x = 0) → ∀ j, D.multiplier j (T x) = 0)
    (comm : ∀ g x, T ((R.spin i).ρ g x) = (R.spin i).ρ g (T x))
    (metric : J →ₗ[ℝ] R.C i → ℝ)
    (dual : ∀ v x, θ (R.J i v) x = v ⬝ᵥ metric (D.jet x))
    (parity : ∀ x, metric (D.jet (T x)) = ε • metric (D.jet x))
    (rot : ∀ g, C.Invariant D.energy θ
      ((R.spin i).ρ g).toContinuousLinearMap.toLinearMap 1 t₀ t₁)
    (times : t₀ < t₁) (symm : C.Invariant D.energy θ T (-1) t₀ t₁)
    (bg : T b = b) (sq : ∀ x, T (T x) = x) (sign : ε = 1 ∨ ε = -1) :
    (∀ x j, D.first b x j = 0) ∧
    ∃ (n : ℕ) (Y : Frame E (R.C i) (R.C i) (Fin n)),
      Y.momentum = R.J i ∧ Y.Connected D.energy b T ε 1 ∧ Y.Symplectic 1 θ ∧
      (∀ x j, (Y.readout θ).h j ((R.spin i).proj x) =
        metric (D.jet ((R.spin i).proj x)) j) ∧ Y.ProjectedLaw (R.spin i) θ := by
  have static := C.stationary_of_action D.smooth times rest
  have zero := D.homogeneous_first flat static multipliers τ homogeneous generates
  have rotation : (R.spin i).RotationAction θ :=
    ⟨t₀,t₁,times,fun g => C.affine (Or.inl rfl) (rot g)⟩
  have stable := C.stability (D.smooth.differentiable (by norm_num)) p8
  exact ⟨zero, homogeneous_from_canonical_of_tests c R i zero stable p9 idem slice
    pres comm metric dual parity rotation times (C.affine (Or.inr rfl) symm) bg sq sign⟩

end ADM
end FormalizingStuff.CaldeiraLeggettGravity
