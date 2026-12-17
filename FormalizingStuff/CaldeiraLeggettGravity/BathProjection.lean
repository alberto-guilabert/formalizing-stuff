module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMBath

/-! # Dual coordinates on a projected canonical bath

A projector self-adjoint for the one-form need not be orthogonal for
the coordinate dot product. Its impulse block is the transpose of its
position block. A basis of the latter range determines both insertions.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField.BathProjection

variable {B : Type} [Fintype B] [DecidableEq B]
    (L : Metric →ₗ[ℝ] State B) (P : State B →ₗ[ℝ] State B)
    (val : ∀ h, metric (L h) = h)
    (slice : ∀ x, lapseShift x = 0 → lapseShift (P x) = 0)
    (fixed : ∀ x, metric x = 0 → metric (P x) = 0)
    (lift : ∀ h, ∃ k, P (L h) = L k)
    (adj : ∀ x y, theta B (P x) y = theta B x (P y))
    (idem : ∀ x, P (P x) = P x)

def A := (positionMap B).comp (P.comp (liftFrame L).position)

include val slice fixed lift adj in
omit [DecidableEq B] in
theorem preserve (q p) :
    let y := P ((liftFrame L).bath q p)
    y = (liftFrame L).bath (position y) (impulse y) := by
  apply recover_lift L val
  · apply slice
    rw [lift_bath]; rfl
  · apply fixed
    rw [lift_bath]; rfl
  · intro h
    obtain ⟨k,hk⟩ := lift h
    rw [adj, hk, lift_orth L val]

include val slice fixed lift adj in
theorem action (q p) :
    P ((liftFrame L).bath q p) =
      (liftFrame L).bath (A L P q) ((LinearMap.toMatrix' (A L P))ᵀ *ᵥ p) := by
  let F := liftFrame L
  let y := fun q p => P (F.bath q p)
  have he (r s u v) : impulse (y r s) ⬝ᵥ u = s ⬝ᵥ position (y u v) := by
    have h := adj (F.bath r s) (F.bath u v)
    change theta B (y r s) (F.bath u v) = theta B (F.bath r s) (y u v) at h
    have hy (a b) : y a b = F.bath (position (y a b)) (impulse (y a b)) :=
      preserve L P val slice fixed lift adj a b
    rw [hy r s, hy u v] at h
    exact (lift_canonical L _ _ _ _).symm.trans (h.trans (lift_canonical L _ _ _ _))
  have pos : position (y q p) = A L P q := by
    have e : y q 0 = P (F.position q) := by simp [y, Frame.bath]
    change position (y q p) = position (P (F.position q))
    rw [← e]
    funext i
    have h := (he 0 (Pi.single i 1) q p).symm.trans (he 0 (Pi.single i 1) q 0)
    simpa only [single_one_dotProduct] using h
  have imp : impulse (y q p) = (LinearMap.toMatrix' (A L P))ᵀ *ᵥ p := by
    funext i
    have h := he q p (Pi.single i 1) 0
    rw [dotProduct_single_one] at h
    rw [h, ← single_one_dotProduct i ((LinearMap.toMatrix' (A L P))ᵀ *ᵥ p),
      dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec]
    simp only [y, Frame.bath, map_zero, add_zero]
    rfl
  exact (preserve L P val slice fixed lift adj q p).trans (congrArg₂ F.bath pos imp)

open Module

abbrev Index := Fin (finrank ℝ (LinearMap.range (A L P)))

def basis := (finBasis ℝ (LinearMap.range (A L P))).equivFun

def insert := (LinearMap.range (A L P)).subtype.comp (basis L P).symm.toLinearMap

def read := (basis L P).toLinearMap.comp (A L P).rangeRestrict

omit [DecidableEq B] in
theorem insert_read (q) : insert L P (read L P q) = A L P q := by
  simp [insert, read]

include val slice fixed lift adj idem in
theorem read_insert (q) : read L P (insert L P q) = q := by
  have id (r) : A L P (A L P r) = A L P r := by
    let F := liftFrame L
    have e (s) : P (F.position s) = F.position (A L P s) := by
      simpa only [F, Frame.bath, map_zero, add_zero, mulVec_zero] using
        action L P val slice fixed lift adj s 0
    have h := idem (F.position r)
    rw [e, e] at h
    have t := congrArg position h
    exact t
  have e : (A L P).rangeRestrict (insert L P q) = (basis L P).symm q := by
    apply Subtype.ext
    change A L P ((basis L P).symm q).val = ((basis L P).symm q).val
    obtain ⟨r, hr⟩ := ((basis L P).symm q).property
    rw [← hr, id]
  change basis L P ((A L P).rangeRestrict _) = _
  rw [e, LinearEquiv.apply_symm_apply]

def dual := (LinearMap.toMatrix' (read L P))ᵀ.mulVecLin

def dualRead := (LinearMap.toMatrix' (insert L P))ᵀ.mulVecLin

theorem dual_proj (p) :
    dual L P (dualRead L P p) = (LinearMap.toMatrix' (A L P))ᵀ *ᵥ p := by
  have e : (insert L P).comp (read L P) = A L P := LinearMap.ext (insert_read L P)
  simp only [dual, dualRead, mulVecLin_apply]
  rw [mulVec_mulVec, ← transpose_mul, ← LinearMap.toMatrix'_comp, e]

theorem dual_pair (p q) : dual L P p ⬝ᵥ q = p ⬝ᵥ read L P q := by
  rw [dotProduct_comm]
  simp only [dual, mulVecLin_apply]
  rw [dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec]

variable {C : Type} (j : (C → ℝ) →ₗ[ℝ] Metric)

/-- Positions and impulses use dual insertions, including when the
projected bath is zero dimensional. -/
def frame : Frame (State B) C C (Index L P) where
  metric := L.comp j
  momentum := (gravity B).comp j
  position := (liftFrame L).position.comp (insert L P)
  impulse := (liftFrame L).impulse.comp (dual L P)

theorem bath_eq (q p) : (frame L P j).bath q p =
    (liftFrame L).bath (insert L P q) (dual L P p) := rfl

include val slice fixed lift adj idem

theorem dual_inverse (p) : dualRead L P (dual L P p) = p := by
  have e : (read L P).comp (insert L P) = LinearMap.id :=
    LinearMap.ext (read_insert L P val slice fixed lift adj idem)
  simp only [dualRead, dual, mulVecLin_apply, mulVec_mulVec, ← transpose_mul,
    ← LinearMap.toMatrix'_comp, e, LinearMap.toMatrix'_id, transpose_one, one_mulVec]

omit idem in
theorem projected (q p) :
    P ((liftFrame L).bath q p) = (frame L P j).bath (read L P q) (dualRead L P p) := by
  rw [action L P val slice fixed lift adj, bath_eq, insert_read, dual_proj]

theorem inside (q p) : P ((frame L P j).bath q p) = (frame L P j).bath q p := by
  rw [bath_eq, projected L P val slice fixed lift adj j,
    read_insert L P val slice fixed lift adj idem, dual_inverse L P val slice fixed lift adj idem]
  rfl

theorem canonical (q p u v) :
    theta B ((frame L P j).bath q p) ((frame L P j).bath u v) = p ⬝ᵥ u := by
  rw [bath_eq, bath_eq, lift_canonical, dual_pair, read_insert L P val slice fixed lift adj idem]

theorem pairing [Fintype C] [DecidableEq C] (zero : ∀ h y, theta B (L h) y = 0)
    (h q π p u v w z) :
    theta B ((frame L P j).lift h q π p) ((frame L P j).lift u v w z) =
      π ⬝ᵥ ((LinearMap.toMatrix' j)ᵀ * LinearMap.toMatrix' j) *ᵥ u + p ⬝ᵥ v := by
  have he (i r k s) : (frame L P j).lift i r k s =
      (liftFrame L).lift (j i) (insert L P r) (j k) (dual L P s) := rfl
  rw [he, he, lift_pairing L val zero, dual_pair, read_insert L P val slice fixed lift adj idem,
    ← mulVec_mulVec, dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec, dotProduct_comm (j u)]

omit idem in
theorem covers (sl : ∀ h, lapseShift (L h) = 0)
    (ml : ∀ h, ∃ v, P (L h) = L (j v))
    (mp : ∀ u, ∃ v, P (gravity B u) = gravity B (j v))
    (x : State B) (hl : lapseShift x = 0) (hx : P x = x) :
    ∃ h q π p, (frame L P j).lift h q π p = x := by
  obtain ⟨h,q,π,p,e⟩ := lift_covers L val sl x hl
  obtain ⟨v,hv⟩ := ml h
  obtain ⟨w,hw⟩ := mp π
  refine ⟨v,read L P q,w,dualRead L P p,?_⟩
  have form {I K : Type} (F : Frame (State B) I I K) (a b c d) :
      F.lift a b c d = F.metric a + F.momentum c + F.bath b d := by
    simp only [Frame.lift, Frame.bath]
    abel
  rw [form] at e ⊢
  change L h + gravity B π + (liftFrame L).bath q p = x at e
  have t := congrArg P e
  rw [map_add, map_add, hv, hw, projected L P val slice fixed lift adj j, hx] at t
  exact t

theorem reversal (T : State B →ₗ[ℝ] State B)
    (same : ∀ y, metric (T y) = metric y)
    (tl : ∀ y, lapseShift y = 0 → lapseShift (T y) = 0)
    (even : ∀ h, T (L h) = L h)
    (law : ∀ y z, (-1 : ℝ) * theta B (T y) (T z) = theta B y z)
    (comm : ∀ y, T (P y) = P (T y)) :
    ∃ a b c d : Matrix (Index L P) (Index L P) ℝ, ∀ q p,
      T ((frame L P j).bath q p) = (frame L P j).bath (a *ᵥ q + b *ᵥ p) (c *ᵥ q + d *ᵥ p) := by
  let F := frame L P j
  let Q := (read L P).comp ((positionMap B).comp T)
  let V := (dualRead L P).comp ((impulseMap B).comp T)
  let block := fun (f : State B →ₗ[ℝ] (Index L P → ℝ)) (k : (Index L P → ℝ) →ₗ[ℝ] State B) =>
    LinearMap.toMatrix' (f.comp k)
  refine ⟨block Q F.position, block Q F.impulse, block V F.position, block V F.impulse, ?_⟩
  intro q p
  let y := T (F.bath q p)
  have fy : P y = y := by
    unfold y F
    rw [← comm, inside L P val slice fixed lift adj idem]
  have ey : y = (liftFrame L).bath (position y) (impulse y) := by
    apply recover_lift L val
    · apply tl
      unfold F
      rw [bath_eq, lift_bath]; rfl
    · unfold y F
      rw [same, bath_eq, lift_bath]; rfl
    · intro h
      have e := law (F.bath q p) (L h)
      rw [even, neg_one_mul, show F = frame L P j from rfl, bath_eq, lift_orth L val,
        neg_eq_zero] at e
      exact e
  have eq : T (F.bath q p) = F.bath (Q (F.bath q p)) (V (F.bath q p)) :=
    fy.symm.trans ((congrArg P ey).trans
      (projected L P val slice fixed lift adj j _ _))
  simp only [block, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  simpa only [Frame.bath, map_add] using eq

end FormalizingStuff.CaldeiraLeggettGravity.ADMField.BathProjection
