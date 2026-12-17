module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMIdentification

/-! # A canonical bath complement for homogeneous time reversal

Average the metric lift under the involution. Its environmental position
component fixes the dual momentum correction in (B12). Work on the full
homogeneous canonical space with lapse and shift variations set to zero.
-/

@[expose] public section
noncomputable section
open Matrix
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField

variable {B : Type} [Fintype B] (T : State B →ₗ[ℝ] State B)

def evenMetric : Metric →ₗ[ℝ] State B :=
  (2 : ℝ)⁻¹ • (geometry B + T.comp (geometry B))

def positionMap (B : Type) : State B →ₗ[ℝ] (B → ℝ) where
  toFun := position
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def impulseMap (B : Type) : State B →ₗ[ℝ] (B → ℝ) where
  toFun := impulse
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (L : Metric →ₗ[ℝ] State B)

def liftGraph := LinearMap.toMatrix' ((positionMap B).comp (L))

omit [Fintype B] in
theorem liftGraph_apply (h) : liftGraph L *ᵥ h = position (L h) :=
  LinearMap.toMatrix'_mulVec _ _

def liftFrame : Frame (State B) (Fin 6) (Fin 6) B where
  metric := L
  momentum := gravity B
  position :=
    { toFun := fun q => state 0 0 0 q 0
      map_add' := by intro u v; funext i; rcases i with i | i | i | i | i <;> simp [state]
      map_smul' := by intro a u; funext i; rcases i with i | i | i | i | i <;> simp [state] }
  impulse :=
    { toFun := fun p => state 0 0 (-(liftGraph L)ᵀ *ᵥ p) 0 p
      map_add' := by
        intro u v
        funext i
        rcases i with i | i | i | i | i <;> simp [state, mulVec_add]
      map_smul' := by
        intro a u
        funext i
        rcases i with i | i | i | i | i <;> simp [state, mulVec_smul] }

theorem lift_bath (q p) :
    (liftFrame L).bath q p = state 0 0 (-((liftGraph L)ᵀ *ᵥ p)) q p := by
  funext i
  rcases i with i | i | i | i | i <;> simp [Frame.bath, liftFrame, state, neg_mulVec]

theorem lift_canonical (q p u v) :
    theta B ((liftFrame L).bath q p) ((liftFrame L).bath u v) = p ⬝ᵥ u := by
  rw [lift_bath, lift_bath]
  change (-((liftGraph L)ᵀ *ᵥ p)) ⬝ᵥ 0 + p ⬝ᵥ u = _
  rw [dotProduct_zero, zero_add]


def graph := liftGraph (evenMetric T)

omit [Fintype B] in
theorem graph_apply (h) : graph T *ᵥ h = position (evenMetric T h) :=
  liftGraph_apply _ h

def timeFrame := liftFrame (evenMetric T)

theorem time_bath (q p) :
    (timeFrame T).bath q p = state 0 0 (-((graph T)ᵀ *ᵥ p)) q p :=
  lift_bath _ q p

theorem canonical (q p u v) :
    theta B ((timeFrame T).bath q p) ((timeFrame T).bath u v) = p ⬝ᵥ u :=
  lift_canonical _ q p u v

section GeneralLift
variable (val : ∀ h, metric (L h) = h)
include val

theorem test_lift (x : State B) (h : Metric) :
    theta B x (L h) = (momentum x + (liftGraph L)ᵀ *ᵥ impulse x) ⬝ᵥ h := by
  rw [theta_apply, val, add_dotProduct, dotProduct_comm ((liftGraph L)ᵀ *ᵥ _),
    dotProduct_transpose_mulVec, liftGraph_apply]

/-- The corrected bath is the kernel of the canonical tests against
the metric lift inside the fixed-geometry variations. -/
theorem recover_lift (x : State B) (hl : lapseShift x = 0) (hm : metric x = 0)
    (orth : ∀ h, theta B x (L h) = 0) :
    x = (liftFrame L).bath (position x) (impulse x) := by
  rw [lift_bath]
  refine state_ext hl hm ?_ rfl rfl
  change momentum x = -((liftGraph L)ᵀ *ᵥ impulse x)
  apply eq_neg_of_add_eq_zero_left
  funext i
  have h := orth (Pi.single i 1)
  rw [test_lift L val, dotProduct_single_one] at h
  exact h


theorem lift_orth (q p h) : theta B ((liftFrame L).bath q p) (L h) = 0 := by
  rw [test_lift L val, lift_bath]
  change (-((liftGraph L)ᵀ *ᵥ p) + (liftGraph L)ᵀ *ᵥ p) ⬝ᵥ h = 0
  rw [neg_add_cancel, zero_dotProduct]

/-- The entire frame pulls the canonical one-form back to Darboux form. -/
theorem lift_pairing (zero : ∀ h y, theta B (L h) y = 0) (h q π p u v w z) :
    theta B ((liftFrame L).lift h q π p) ((liftFrame L).lift u v w z) =
      π ⬝ᵥ u + p ⬝ᵥ v := by
  let F := liftFrame L
  have form (i j k m) : F.lift i j k m = L i + gravity B k + F.bath j m := by
    simp only [F, Frame.lift, Frame.bath, liftFrame]
    abel
  have orth : theta B (F.bath q p) (L u) = 0 := lift_orth L val q p u
  have hm : metric (F.bath v z) = 0 := by rw [lift_bath]; rfl
  change theta B (F.lift _ _ _ _) (F.lift _ _ _ _) = _
  rw [form, form]
  simp only [map_add, LinearMap.add_apply, zero, gravity_theta, theta_gravity, val, hm,
    dotProduct_zero, orth, zero_add, add_zero]
  exact congrArg (π ⬝ᵥ u + ·) (lift_canonical L q p v z)

/-- Every variation of the canonical variables at fixed lapse and shift
has coordinates in the constructed frame. -/
theorem lift_covers (he : ∀ h, lapseShift (L h) = 0) (x : State B) (hl : lapseShift x = 0) :
    ∃ h q π p, (liftFrame L).lift h q π p = x := by
  let h := metric x
  let y := x - L h
  let π := momentum y + (liftGraph L)ᵀ *ᵥ impulse y
  let z := y - gravity B π
  have hz : lapseShift z = 0 := by
    change lapseShift x - lapseShift (L h) - 0 = 0
    rw [hl, he h, sub_zero, sub_zero]
  have hm : metric z = 0 := by
    change h - metric (L h) - 0 = 0
    rw [val, sub_self, sub_zero]
  have ho (u) : theta B z (L u) = 0 := by
    unfold z
    rw [map_sub, LinearMap.sub_apply, test_lift L val y, theta_gravity, val]
    exact sub_self _
  have hb := recover_lift L val z hz hm ho
  refine ⟨h, position z, π, impulse z, ?_⟩
  calc
    _ = L h + gravity B π + (liftFrame L).bath (position z) (impulse z) := by
      simp only [Frame.lift, Frame.bath, liftFrame]
      abel
    _ = x := by rw [← hb]; unfold z y; abel
end GeneralLift

omit [Fintype B] in
theorem even_fixed (sq : ∀ x, T (T x) = x) (h) :
    T (evenMetric T h) = evenMetric T h := by
  simp only [evenMetric, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    map_smul, map_add, sq]
  rw [add_comm]

variable (geom : ∀ x, metric (T x) = metric x)
include geom

omit [Fintype B] in
theorem even_value (h) : metric (evenMetric T h) = h := by
  change (2 : ℝ)⁻¹ • (h + metric (T (geometry B h))) = h
  rw [geom, show metric (geometry B h) = h from rfl, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]

theorem test_even (x : State B) (h : Metric) :
    theta B x (evenMetric T h) = (momentum x + (graph T)ᵀ *ᵥ impulse x) ⬝ᵥ h :=
  test_lift _ (even_value T geom) x h

/-- The corrected bath is the kernel of the canonical tests against
the even metric lift inside the fixed-geometry variations. -/
theorem recover_bath (x : State B) (hl : lapseShift x = 0) (hm : metric x = 0)
    (orth : ∀ h, theta B x (evenMetric T h) = 0) :
    x = (timeFrame T).bath (position x) (impulse x) :=
  recover_lift _ (even_value T geom) x hl hm orth

variable (sq : ∀ x, T (T x) = x) (l : ∀ x, lapseShift x = 0 → lapseShift (T x) = 0)
    (law : ∀ x y, (-1 : ℝ) * theta B (T x) (T y) = theta B x y)
include sq l law

theorem bath_preserved (q p) :
    let y := T ((timeFrame T).bath q p)
    y = (timeFrame T).bath (position y) (impulse y) := by
  apply recover_bath T geom
  · apply l
    rw [time_bath]
    rfl
  · rw [geom, time_bath]
    rfl
  · intro h
    have he := law ((timeFrame T).bath q p) (evenMetric T h)
    rw [even_fixed T sq, test_even T geom ((timeFrame T).bath q p), time_bath] at he
    change -1 * theta B (T _) _ = (-((graph T)ᵀ *ᵥ p) + (graph T)ᵀ *ᵥ p) ⬝ᵥ h at he
    rw [neg_add_cancel, zero_dotProduct, neg_one_mul, neg_eq_zero] at he
    rw [time_bath]
    exact he

/-- Obtain the bath involution needed for the parity exchange without
assuming the bath subspace or the four transformation blocks. -/
theorem bath_reversal [DecidableEq B] :
    ∃ A : Matrix B B ℝ, A * A = 1 ∧ ∀ q p,
      T ((timeFrame T).bath q p) = (timeFrame T).bath (A *ᵥ q) (-(Aᵀ *ᵥ p)) := by
  let F := timeFrame T
  let Q := (positionMap B).comp T
  let P := (impulseMap B).comp T
  let block := fun (f : State B →ₗ[ℝ] (B → ℝ)) (j : (B → ℝ) →ₗ[ℝ] State B) =>
    LinearMap.toMatrix' (f.comp j)
  refine ⟨block Q F.position, F.time_point_of_signed
    (fun q p u v => law _ _) sq (canonical T) _ (block Q F.impulse)
      (block P F.position) (block P F.impulse) ?_⟩
  intro q p
  have he := bath_preserved T geom sq l law q p
  change T (F.bath q p) = F.bath (Q (F.bath q p)) (P (F.bath q p)) at he
  simp only [block, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  simpa only [Frame.bath, map_add] using he

omit l in
/-- The entire frame pulls the canonical one-form back to Darboux form. -/
theorem frame_pairing (h q π p u v w z) :
    theta B ((timeFrame T).lift h q π p) ((timeFrame T).lift u v w z) =
      π ⬝ᵥ u + p ⬝ᵥ v := by
  apply lift_pairing _ (even_value T geom)
  intro i y
  have hz (x) : theta B (geometry B i) x = 0 := by
    change (0 : Metric) ⬝ᵥ metric x + (0 : B → ℝ) ⬝ᵥ position x = 0
    rw [zero_dotProduct, zero_dotProduct, zero_add]
  have ht := law (geometry B i) (T y)
  rw [sq, hz, neg_one_mul, neg_eq_zero] at ht
  simp only [evenMetric, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    map_smul, map_add, hz, ht, add_zero, smul_zero]

omit law in
/-- Obtain (90) for the full homogeneous canonical variables directly
from exact regulated time symmetry and the metric transformation law. -/
theorem time_normal [DecidableEq B] {d : ℕ} (D : Energy B d) (F : Flux B d)
    (s : Set FourierStability.Wave) {a b : ℝ} (ab : a < b)
    (hs : MeasureTheory.volume.real s ≠ 0)
    (inv : ∀ x v, action D F s a b (fun t _ => T (x + (a + b - t) • v)) =
      action D F s a b (fun t _ => x + t • v)) :
    ∃ X : Exchange B, ∀ h q π p,
      T (((timeFrame T).exchange X).lift h q π p) =
        ((timeFrame T).exchange X).lift h q (-π) (-p) := by
  have sym := time_affine D F s a b T hs inv
  obtain ⟨A,ha,act⟩ := bath_reversal T geom sq l (sym.signed ab (homogeneous_smooth D).continuous)
  obtain ⟨X,hX⟩ := Exchange.exists_of_involution A ha (Or.inl (rfl : (1 : ℝ) = 1))
  have hm (h) : T ((timeFrame T).metric h) = (timeFrame T).metric ((1 : ℝ) • h) := by
    rw [one_smul]
    exact even_fixed T sq h
  have hp (π) : T ((timeFrame T).momentum π) = (timeFrame T).momentum ((-1 : ℝ) • π) := by
    rw [neg_one_smul]
    exact reverse_gravity ab sym sq l geom π
  refine ⟨X, fun h q π p => ?_⟩
  obtain ⟨hq,hp'⟩ := X.intertwine hX q p
  rw [Frame.exchange_lift, (timeFrame T).time_lift A hm hp act, hq, hp',
    one_smul, one_smul, neg_one_smul, neg_one_smul, Frame.exchange_lift]

omit sq law in
/-- Every variation of the canonical variables at fixed lapse and shift
has coordinates in the constructed frame. -/
theorem covers (x : State B) (hl : lapseShift x = 0) :
    ∃ h q π p, (timeFrame T).lift h q π p = x := by
  apply lift_covers _ (even_value T geom) _ x hl
  intro h
  change (2 : ℝ)⁻¹ • ((0 : Fin 4 → ℝ) + lapseShift (T (geometry B h))) = 0
  rw [l _ rfl, add_zero, smul_zero]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
