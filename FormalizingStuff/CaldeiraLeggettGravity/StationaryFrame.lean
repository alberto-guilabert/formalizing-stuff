module

public import FormalizingStuff.CaldeiraLeggettGravity.PairedADM
import Mathlib.Tactic.Linarith

/-! # Symmetries and nondegeneracy on the stationary graph

Only invariance on the image of the jet insertion is needed. The ambient
Hessian can be singular. The full momentum test controls the retained
block by testing first against projected and then discarded directions.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation Auxiliary

variable {E U M N B C G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype U] [DecidableEq U] (Q : E →L[ℝ] E →L[ℝ] ℝ) (A : (U → ℝ) →ₗ[ℝ] E)

namespace Frame

def stationaryFrame (F : Frame E M N B) : Frame E M N B where
  metric := (eliminate Q A).comp F.metric
  position := (eliminate Q A).comp F.position
  momentum := (eliminate Q A).comp F.momentum
  impulse := (eliminate Q A).comp F.impulse

variable (F : Frame E M N B)

theorem stationary_lift (h q π p) :
    (F.stationaryFrame Q A).lift h q π p = eliminate Q A (F.lift h q π p) := by
  simp only [stationaryFrame, lift, LinearMap.comp_apply, map_add]

theorem stationary_bath (q p) :
    (F.stationaryFrame Q A).bath q p = eliminate Q A (F.bath q p) := by
  simp only [stationaryFrame, bath, LinearMap.comp_apply, map_add]

end Frame

theorem Auxiliary.commute (hk : IsUnit (Frame.block Q A A).det) (f : E → E)
    (add : ∀ x y, f (x + y) = f x + f y)
    (pres : ∀ u, ∃ v, f (A u) = A v) (x : E)
    (crit : ∀ u, Q (A u) (f (eliminate Q A x)) = 0) :
    f (eliminate Q A x) = eliminate Q A (f x) := by
  obtain ⟨v,hv⟩ := pres (correction Q A x)
  rw [eval, add, hv] at crit ⊢
  rw [(stationary_iff Q A hk (f x) v).mp crit, eval]

/-- Invariance on the compatible subspace implies that reversal commutes
with eliminating the auxiliary directions. No extension of the invariance
identity to arbitrary jets is required. -/
theorem Auxiliary.time (hk : IsUnit (Frame.block Q A A).det)
    (sym : ∀ x y, Q x y = Q y x) (T : E →ₗ[ℝ] E) (invol : ∀ x, T (T x) = x)
    (pres : ∀ u, ∃ v, T (A u) = A v)
    (L : Submodule ℝ E) (inv : ∀ x ∈ L, Q (T x) (T x) = Q x x)
    (aux : ∀ u, A u ∈ L) (x : E) (hx : x ∈ L) :
    T (eliminate Q A x) = eliminate Q A (T x) := by
  apply commute Q A hk T (map_add T) pres x
  intro u
  obtain ⟨v,hv⟩ := pres u
  have hT : T (A v) = A u := by rw [← hv, invol]
  have hy : eliminate Q A x ∈ L := L.add_mem hx (aux _)
  have hi := inv _ (L.add_mem (aux v) hy)
  simp only [map_add, add_apply] at hi
  rw [sym (T (eliminate Q A x)) (T (A v)), sym (eliminate Q A x) (A v),
    inv _ (aux v), inv _ hy, hT, stationary Q A hk] at hi
  linarith only [hi]

variable [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G} [IsInvInvariant μ]
    [CompleteSpace E] {H : E → ℝ} {b : E} (S : Spin μ H b)

theorem Spin.stationary (smooth : ContDiffAt ℝ 2 H b)
    (hk : IsUnit (Frame.block (hessian H b) A A).det) (pres : ∀ u, ∃ v, S.proj (A u) = A v)
    (x : E) : S.proj (eliminate (hessian H b) A x) = eliminate (hessian H b) A (S.proj x) := by
  apply Auxiliary.commute _ _ hk S.proj _ pres x
  · intro u
    obtain ⟨v,hv⟩ := pres u
    rw [← S.adjoint smooth, hv, Auxiliary.stationary _ _ hk]
  · intro y z
    simp only [proj, project, map_add, smul_add]
    exact integral_add (S.integrable y) (S.integrable z)

variable [Fintype C] [DecidableEq C] [Fintype N] [DecidableEq N]

omit [Fintype U] [DecidableEq U] in
/-- A retained momentum that pairs to zero with the retained frame also
pairs to zero with the auxiliary directions by stationarity. Self-adjoint
spin projection then allows testing against *every* original momentum. -/
theorem Spin.retained (smooth : ContDiffAt ℝ 2 H b)
    (P : (C → ℝ) →ₗ[ℝ] E) (R : (N → ℝ) →ₗ[ℝ] E)
    (full : IsUnit (Frame.block (hessian H b) P P).det)
    (inside : ∀ v, S.proj (R v) = R v)
    (span : ∀ u, ∃ v w, S.proj (P u) = R v + A w)
    (cover : ∀ v, ∃ u, P u = R v) (inj : ∀ v, R v = 0 → v = 0)
    (crit : ∀ w v, hessian H b (A w) (R v) = 0) :
    IsUnit (Frame.block (hessian H b) R R).det := by
  let K := Frame.block (hessian H b) R R
  suffices ∀ v, K *ᵥ v = 0 → v = 0 by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro v w he
    exact sub_eq_zero.mp (this (v - w) (by rw [mulVec_sub, he, sub_self]))
  intro v hv
  obtain ⟨u,hu⟩ := cover v
  let F := Frame.block (hessian H b) P P
  have hz : F *ᵥ u = 0 := by
    funext i
    obtain ⟨d,w,hd⟩ := span (Pi.single i 1)
    have he : Pi.single i 1 ⬝ᵥ F *ᵥ u = d ⬝ᵥ K *ᵥ v := by
      unfold F K
      rw [Frame.pairing, Frame.pairing, hu, ← inside v, ← S.adjoint smooth, hd,
        map_add, add_apply, crit, add_zero, inside]
    rw [single_one_dotProduct, hv, dotProduct_zero] at he
    exact he
  have hf := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det F).mpr full)
  have eq : u = 0 := hf (hz.trans (mulVec_zero F).symm)
  apply inj
  rw [← hu, eq, map_zero]

end FormalizingStuff.CaldeiraLeggettGravity
