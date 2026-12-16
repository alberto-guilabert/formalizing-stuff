module

public import FormalizingStuff.CaldeiraLeggettGravity.Parity
public import FormalizingStuff.CaldeiraLeggettGravity.PointTransform
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Extracting the point action from off-shell canonical histories

Work per unit volume on homogeneous histories. The integral is already
written after changing the time variable. Both time orientations use
the same interval. No localization to infinitesimal time intervals is
needed. The endpoint data may vary between histories.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The restriction of action invariance to straight paths. θ is the
canonical bilinear form θ(x,v) = momentum(x) · coordinate(v).
The orientation σ is +1 for a rotation and −1 for time reversal. -/
def AffineSymmetry (H : E → ℝ) (θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (T : E →ₗ[ℝ] E) (σ a b : ℝ) : Prop :=
  ∀ x v : E, (∫ t in a..b, σ * θ (T (x + t • v)) (T v) - H (T (x + t • v))) =
    ∫ t in a..b, θ (x + t • v) v - H (x + t • v)

namespace AffineSymmetry
variable {H : E → ℝ} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {T : E →ₗ[ℝ] E} {σ a b : ℝ}
  (h : AffineSymmetry H θ T σ a b) (ab : a < b)
include h ab

theorem static (x : E) : H (T x) = H x := by
  have he := h x 0
  simp only [smul_zero, add_zero, map_zero, mul_zero, zero_sub,
    intervalIntegral.integral_const, smul_eq_mul] at he
  exact neg_injective (mul_left_cancel₀ (sub_ne_zero.mpr ab.ne') he)

theorem signed (hc : Continuous H) (x v : E) : σ * θ (T x) (T v) = θ x v := by
  let L := fun (x : E) (t : ℝ) => θ (x + t • v) v - H (x + t • v)
  let δ := fun y => σ * θ (T y) (T v) - θ y v
  have il (y : E) : IntervalIntegrable (L y) volume a b := by
    apply Continuous.intervalIntegrable
    simp only [L, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  have idel (y : E) : IntervalIntegrable (fun t : ℝ => δ y + t * δ v) volume a b := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hd (y : E) : (∫ t in a..b, δ y + t * δ v) = 0 := by
    have he := h y v
    rw [show (fun t : ℝ => σ * θ (T (y + t • v)) (T v) - H (T (y + t • v))) =
        (fun t => L y t + (δ y + t * δ v)) by
      funext t
      rw [h.static ab]
      simp only [δ, L, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring, intervalIntegral.integral_add (il y) (idel y)] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  have he := congrArg (fun z => z - (∫ t in a..b, δ 0 + t * δ v)) (hd x)
  change (∫ t in a..b, δ x + t * δ v) - (∫ t in a..b, δ 0 + t * δ v) = _ at he
  rw [← intervalIntegral.integral_sub (idel x) (idel 0)] at he
  rw [hd 0] at he
  simp only [sub_zero, add_sub_add_right_eq_sub,
    show δ 0 = 0 by simp [δ], intervalIntegral.integral_const, smul_eq_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr ab.ne'))

end AffineSymmetry

namespace Frame
variable {M C B : Type} [Fintype B] [DecidableEq B] (F : Frame E M C B)

/-- Before imposing the canonical law, allow all four bath submatrices.
The only representation input here is preservation of the bath subspace. -/
theorem time_point_of_signed {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {T : E →ₗ[ℝ] E}
    (signed : ∀ q p u v, (-1 : ℝ) * θ (T (F.bath q p)) (T (F.bath u v)) =
      θ (F.bath q p) (F.bath u v))
    (sq : ∀ x, T (T x) = x)
    (canonical : ∀ q p u v, θ (F.bath q p) (F.bath u v) = p ⬝ᵥ u)
    (A L N D : Matrix B B ℝ)
    (blocks : ∀ q p, T (F.bath q p) = F.bath (A *ᵥ q + L *ᵥ p) (N *ᵥ q + D *ᵥ p)) :
    A * A = 1 ∧ ∀ q p, T (F.bath q p) = F.bath (A *ᵥ q) (-(Aᵀ *ᵥ p)) := by
  have pres (q p : B → ℝ) (l : Empty → ℝ) (u v : B → ℝ) (dl : Empty → ℝ) :
      (N *ᵥ q + D *ᵥ p + (0 : Matrix B Empty ℝ) *ᵥ l) ⬝ᵥ
      (A *ᵥ u + L *ᵥ v + (0 : Matrix B Empty ℝ) *ᵥ dl) = (-1 : ℝ) * (p ⬝ᵥ u) := by
    have e := signed q p u v
    rw [blocks, blocks, canonical, canonical] at e
    simp only [zero_mulVec, add_zero]
    linarith only [e]
  obtain ⟨_, hd, hl, _, hn, _⟩ := point_transform A L N D 0 0 (-1) (Or.inr rfl) pres
  have act (q p) : T (F.bath q p) = F.bath (A *ᵥ q) (D *ᵥ p) := by simp [blocks, hl, hn]
  have ha : A * A = 1 := by
    apply Matrix.mulVec_injective
    funext q i
    have he := sq (F.bath q 0)
    rw [act, act] at he
    have ee := congrArg (θ (F.bath 0 (Pi.single i 1))) he
    rw [canonical, canonical, single_one_dotProduct, single_one_dotProduct] at ee
    rw [← mulVec_mulVec, one_mulVec]
    exact ee
  refine ⟨ha, fun q p => ?_⟩
  rw [act, hd, Matrix.inv_eq_left_inv ha, neg_one_smul, neg_mulVec]

/-- Before imposing the canonical law, allow all four bath submatrices.
The only representation input here is preservation of the bath subspace. -/
theorem time_point {H : E → ℝ} {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {T : E →ₗ[ℝ] E} {a b : ℝ}
    (symm : AffineSymmetry H θ T (-1) a b) (ab : a < b) (hc : Continuous H)
    (sq : ∀ x, T (T x) = x)
    (canonical : ∀ q p u v, θ (F.bath q p) (F.bath u v) = p ⬝ᵥ u)
    (A L N D : Matrix B B ℝ)
    (blocks : ∀ q p, T (F.bath q p) = F.bath (A *ᵥ q + L *ᵥ p) (N *ᵥ q + D *ᵥ p)) :
    A * A = 1 ∧ ∀ q p, T (F.bath q p) = F.bath (A *ᵥ q) (-(Aᵀ *ᵥ p)) := by
  exact F.time_point_of_signed (fun q p u v => symm.signed ab hc (F.bath q p) (F.bath u v))
    sq canonical A L N D blocks

omit [DecidableEq B] in
theorem bath_injective {θ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (canonical : ∀ q p u v, θ (F.bath q p) (F.bath u v) = p ⬝ᵥ u)
    (q p : B → ℝ) (hz : F.bath q p = 0) : q = 0 ∧ p = 0 := by
  classical
  constructor
  · funext i
    simpa [hz] using (canonical 0 (Pi.single i 1) q p).symm
  · funext i
    simpa [hz] using (canonical q p (Pi.single i 1) 0).symm

omit [DecidableEq B] in
theorem time_lift {T : E →ₗ[ℝ] E} {ε : ℝ} (A : Matrix B B ℝ)
    (hm : ∀ h, T (F.metric h) = F.metric (ε • h))
    (hπ : ∀ π, T (F.momentum π) = F.momentum (-ε • π))
    (bathAct : ∀ q p, T (F.bath q p) = F.bath (A *ᵥ q) (-(Aᵀ *ᵥ p)))
    (h q π p) :
    T (F.lift h q π p) = F.lift (ε • h) (A *ᵥ q) (-ε • π) (-(Aᵀ *ᵥ p)) := by
  have lift_eq (u x v y) : F.lift u x v y = F.metric u + F.momentum v + F.bath x y := by
    unfold lift bath
    abel
  rw [lift_eq, map_add, map_add, hm, hπ, bathAct, lift_eq]

end Frame
end FormalizingStuff.CaldeiraLeggettGravity
