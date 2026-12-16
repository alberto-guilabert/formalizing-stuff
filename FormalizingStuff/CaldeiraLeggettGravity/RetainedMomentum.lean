module

public import FormalizingStuff.CaldeiraLeggettGravity.StationaryChart

/-! # Retained spatial momenta

The annihilator of both longitudinal copies is exactly the trace plus
TT space in the real coordinates of the ADM symbol. Intersect it with
a spin projector and construct coordinates by a finite basis.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
open JetSymbol

variable {C : Type} [Fintype C] (e : Coordinates C) (k : Wave)

def discarded := (basis e.paired).map (ev k)

def Perp (x : Paired C) : Prop := ∀ u, (discarded e k *ᵥ u) ⬝ᵥ x = 0

/-- Both copies of the trace plus TT condition. -/
def Physical (x : Paired C) : Prop :=
  ∀ r : Fin 2, ∃ (t : ℝ) (B : Tensor), e.write (fun i => x (i,r)) = t • (1 : Tensor) + B ∧
    Bᵀ = B ∧ B.trace = 0 ∧ B *ᵥ k = 0

theorem write_sub (x : Paired C) (u : LongIndex → ℝ) (r : Fin 2) :
    e.write (fun i => (x - discarded e k *ᵥ u) (i,r)) =
      e.write (fun i => x (i,r)) - longitudinal k (fun i => u (i,r)) := by
  rw [discarded, eval_basis]
  change e.write ((fun i => x (i,r)) - e.read (longitudinal k (fun i => u (i,r)))) = _
  rw [map_sub, e.left _ (symmetric _ _)]

theorem physical_perp {x : Paired C} (hx : Physical e k x) : Perp e k x := by
  intro u
  rw [discarded, eval_basis, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  obtain ⟨t,B,h,s,tr,tt⟩ := hx r
  change e.read (longitudinal k (fun i => u (i,r))) ⬝ᵥ (fun i => x (i,r)) = 0
  rw [← e.ortho, e.left _ (symmetric _ _), h, orthogonal _ _ B s tr tt]

variable {k}

theorem decompose (hk : k ≠ 0) (x : Paired C) :
    ∃ u, Physical e k (x - discarded e k *ᵥ u) := by
  have pieces (r : Fin 2) := split hk _ (e.sym (fun i => x (i,r)))
  choose t v B h using pieces
  refine ⟨fun p => v p.2 p.1, fun r => ⟨t r, B r, ?_, (h r).2⟩⟩
  rw [write_sub, (h r).1, add_right_comm, add_sub_cancel_right]

theorem perp_physical (hk : k ≠ 0) {x : Paired C} (hx : Perp e k x) : Physical e k x := by
  obtain ⟨u,hu⟩ := decompose e hk x
  have hz := physical_perp e k hu u
  rw [dotProduct_sub, hx u, zero_sub, neg_eq_zero] at hz
  rwa [dotProduct_self_eq_zero.mp hz, sub_zero] at hu

/-- Orthogonal projector on the original paired momentum coefficients.
Preservation of the longitudinal subspace concerns only the representation. -/
structure Projection (e : Coordinates C) (k : Wave) where
  π : Paired C →ₗ[ℝ] Paired C
  idem : ∀ x, π (π x) = π x
  adj : ∀ x y, π x ⬝ᵥ y = x ⬝ᵥ π y
  preserves : ∀ u, ∃ v, π (discarded e k *ᵥ u) = discarded e k *ᵥ v

namespace Projection
variable {e} (s : Projection e k)

def retained : Submodule ℝ (Paired C) where
  carrier := {x | s.π x = x ∧ Perp e k x}
  zero_mem' := ⟨map_zero _, fun u => dotProduct_zero _⟩
  add_mem' := by
    rintro x y ⟨fx,hx⟩ ⟨fy,hy⟩
    exact ⟨by rw [map_add, fx, fy], fun u => by rw [dotProduct_add, hx, hy, zero_add]⟩
  smul_mem' := by
    rintro a x ⟨fx,hx⟩
    exact ⟨by rw [map_smul, fx], fun u => by rw [dotProduct_smul, hx, smul_zero]⟩

abbrev Index := Fin (Module.finrank ℝ s.retained)

def coordinates : (s.Index → ℝ) ≃ₗ[ℝ] s.retained :=
  (Module.finBasis ℝ s.retained).equivFun.symm

def insert : (s.Index → ℝ) →ₗ[ℝ] Paired C :=
  s.retained.subtype.comp s.coordinates.toLinearMap

theorem fixed (v) : s.π (s.insert v) = s.insert v := (s.coordinates v).property.1

theorem physical (hk : k ≠ 0) (v) : Physical e k (s.insert v) :=
  perp_physical e hk (s.coordinates v).property.2

theorem independent (v w) (he : s.insert v = discarded e k *ᵥ w) : v = 0 := by
  have hz : (discarded e k *ᵥ w) ⬝ᵥ s.insert v = 0 := (s.coordinates v).property.2 w
  rw [← he] at hz
  apply s.coordinates.injective
  rw [map_zero]
  exact Subtype.ext (dotProduct_self_eq_zero.mp hz)

theorem span (hk : k ≠ 0) (u) : ∃ v w, s.π u = s.insert v + discarded e k *ᵥ w := by
  obtain ⟨a,ha⟩ := decompose e hk u
  obtain ⟨w,hw⟩ := s.preserves a
  let x := u - discarded e k *ᵥ a
  have hx : s.π x ∈ s.retained := by
    refine ⟨s.idem x, fun y => ?_⟩
    obtain ⟨z,hz⟩ := s.preserves y
    rw [← s.adj, hz]
    exact physical_perp e k ha z
  refine ⟨s.coordinates.symm ⟨_,hx⟩, w, ?_⟩
  have h : s.insert (s.coordinates.symm ⟨_,hx⟩) = s.π x :=
    congrArg Subtype.val (s.coordinates.apply_symm_apply ⟨_,hx⟩)
  rw [h, show x = _ from rfl, map_sub, hw, sub_add_cancel]

end Projection
end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.SpatialMomentum
