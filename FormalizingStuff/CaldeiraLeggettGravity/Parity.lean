module

public import FormalizingStuff.CaldeiraLeggettGravity.SpinStability
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Canonical parity coordinates, (90)

Construct a partial exchange for an arbitrary real point involution.
The negative projector need not be orthogonal in the original basis.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity
variable {B : Type} [Fintype B] [DecidableEq B]

/-- O projects onto the coordinates whose parity disagrees with the metric.
C and D identify that space with its dual in the invariant metric. -/
structure Exchange (B : Type) [Fintype B] where
  O : Matrix B B ℝ
  C : Matrix B B ℝ
  D : Matrix B B ℝ
  oo : O * O = O
  co : C * O = C
  od : O * D = D
  dc : D * C = O
  ct : Cᵀ = C
  dt : Dᵀ = D

namespace Exchange

/-- Average the Euclidean inner product over the two-element group.
This avoids choosing bases of eigenspaces. -/
theorem exists_of_involution (A : Matrix B B ℝ) (ha : A * A = 1)
    {ε : ℝ} (sign : ε = 1 ∨ ε = -1) :
    ∃ X : Exchange B, A = ε • (1 - X.O - X.O) := by
  let R := ε • A
  have hr : R * R = 1 := by rcases sign with rfl | rfl <;> simp [R, ha]
  let O := (1 / 2 : ℝ) • (1 - R)
  have reflection : 1 - O - O = R := by
    ext i j
    simp [O]
    ring
  have ro : R * O = -O := by
    rw [show O = (1 / 2 : ℝ) • (1 - R) from rfl, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_one, hr, ← neg_sub, smul_neg]
  have oo : O * O = O := by
    calc
      _ = (1 / 2 : ℝ) • (O - R * O) := by
        exact (Matrix.smul_mul (1 / 2 : ℝ) (1 - R) O).trans (by rw [Matrix.sub_mul, Matrix.one_mul])
      _ = O := by
        rw [ro]
        ext i j
        simp
        ring
  let G := 1 + Rᵀ * R
  have hg : IsUnit G.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply PosDef.isUnit
    exact PosDef.one.add_posSemidef (by simpa using posSemidef_conjTranspose_mul_self R)
  have gt : Gᵀ = G := by simp [G]
  have gr : G * R = Rᵀ * G := by
    have hrt : Rᵀ * Rᵀ = 1 := by rw [← transpose_mul, hr, transpose_one]
    unfold G
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hr, Matrix.mul_one,
      Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hrt, Matrix.one_mul, add_comm]
  have go : G * O = Oᵀ * G := by
    simp only [O, transpose_smul, transpose_sub, transpose_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, gr]
  have og : O * G⁻¹ = G⁻¹ * Oᵀ := by
    calc
      _ = G⁻¹ * (G * O) * G⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.one_mul]
      _ = _ := by rw [go, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hg, Matrix.mul_one]
  refine ⟨⟨O, G * O, O * G⁻¹, oo, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, oo]
  · rw [← Matrix.mul_assoc, oo]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, nonsing_inv_mul _ hg, Matrix.one_mul, oo]
  · rw [transpose_mul, gt, go]
  · rw [transpose_mul, transpose_nonsing_inv, gt, og]
  · change A = ε • (1 - O - O)
    rw [reflection]
    rcases sign with rfl | rfl <;> simp [R]

variable (X : Exchange B)

def keep := 1 - X.O

def q (Q P : B → ℝ) := X.keep *ᵥ Q - X.D *ᵥ P

def p (Q P : B → ℝ) := X.C *ᵥ Q + X.keepᵀ *ᵥ P

theorem ee : X.keep * X.keep = X.keep := by
  simp [keep, Matrix.sub_mul, Matrix.mul_sub, X.oo]

theorem ed : X.keep * X.D = 0 := by simp [keep, Matrix.sub_mul, X.od]

theorem ce : X.C * X.keep = 0 := by simp [keep, Matrix.mul_sub, X.co]

omit [DecidableEq B] in
theorem cd : X.C * X.D = X.Oᵀ := by rw [← X.dc, transpose_mul, X.ct, X.dt]

/-- Pullback of the canonical potential, including the exact boundary
term. The two correction terms are the differential of Pᵀ O Q. -/
theorem potential (Q P dQ dP : B → ℝ) :
    X.p Q P ⬝ᵥ X.q dQ dP =
      P ⬝ᵥ dQ - (P ⬝ᵥ X.O *ᵥ dQ + dP ⬝ᵥ X.O *ᵥ Q) := by
  have trans (A : Matrix B B ℝ) (v w : B → ℝ) :
      A *ᵥ v ⬝ᵥ w = v ⬝ᵥ Aᵀ *ᵥ w := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  rw [p, q, add_dotProduct, dotProduct_sub, dotProduct_sub,
    trans X.C, trans X.C, trans X.keepᵀ, trans X.keepᵀ, X.ct, transpose_transpose,
    mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    X.ce, X.cd, X.ee, X.ed, zero_mulVec, zero_mulVec, dotProduct_zero, dotProduct_zero,
    dotProduct_transpose_mulVec, keep, sub_mulVec, one_mulVec, dotProduct_sub]
  ring

theorem recover (Q P : B → ℝ) :
    X.keep *ᵥ X.q Q P + X.D *ᵥ X.p Q P = Q ∧
    X.keepᵀ *ᵥ X.p Q P - X.C *ᵥ X.q Q P = P := by
  have de : X.D * X.keepᵀ = 0 := by
    rw [← X.dt, ← transpose_mul, X.ed, transpose_zero]
  have ec : X.keepᵀ * X.C = 0 := by
    rw [← X.ct, ← transpose_mul, X.ce, transpose_zero]
  have et : X.keepᵀ * X.keepᵀ = X.keepᵀ := by rw [← transpose_mul, X.ee]
  simp only [p, q, mulVec_add, mulVec_sub, mulVec_mulVec, X.ee, et, X.ed, de, ec,
    X.ce, X.dc, X.cd, zero_mulVec, zero_add, sub_zero, add_zero, zero_sub, sub_neg_eq_add]
  simp [keep, sub_mulVec]

theorem intertwine {A : Matrix B B ℝ} {ε : ℝ} (ha : A = ε • (1 - X.O - X.O))
    (Q P : B → ℝ) :
    A *ᵥ X.q Q P = X.q (ε • Q) (-ε • P) ∧
    -(Aᵀ *ᵥ X.p Q P) = X.p (ε • Q) (-ε • P) := by
  have oe : X.O * X.keep = 0 := by simp [keep, Matrix.mul_sub, X.oo]
  have eo : X.keep * X.O = 0 := by simp [keep, Matrix.sub_mul, X.oo]
  have oc : X.Oᵀ * X.C = X.C := by
    simpa only [transpose_mul, X.ct] using congrArg transpose X.co
  have ot : X.Oᵀ * X.keepᵀ = 0 := by rw [← transpose_mul, eo, transpose_zero]
  rw [ha]
  simp only [q, p, transpose_smul, transpose_sub, transpose_one, smul_mulVec, sub_mulVec,
    one_mulVec, mulVec_smul]
  simp only [mulVec_sub, mulVec_add, mulVec_mulVec, X.od, oe, ot, oc, zero_mulVec,
    smul_sub, smul_add, neg_smul, smul_zero]
  constructor <;> abel


/-- Both new variables are independent and exhaust the old bath. -/
def equivalence : ((B → ℝ) × (B → ℝ)) ≃ ((B → ℝ) × (B → ℝ)) where
  toFun z := (X.q z.1 z.2, X.p z.1 z.2)
  invFun z := (X.keep *ᵥ z.1 + X.D *ᵥ z.2, X.keepᵀ *ᵥ z.2 - X.C *ᵥ z.1)
  left_inv z := Prod.ext (X.recover z.1 z.2).1 (X.recover z.1 z.2).2
  right_inv z := by
    have h := X.recover z.1 (-z.2)
    simp only [p, q, mulVec_neg, sub_neg_eq_add, ← sub_eq_add_neg] at h
    rw [← neg_sub (X.keepᵀ *ᵥ z.2) (X.C *ᵥ z.1)] at h
    rw [mulVec_neg, mulVec_neg] at h
    apply Prod.ext
    · simpa only [q, sub_eq_add_neg] using h.1
    · simpa only [p, neg_sub, sub_neg_eq_add, neg_neg] using congrArg Neg.neg h.2

end Exchange

namespace Frame

variable {E M C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Frame E M C B) (X : Exchange B)

def exchange : Frame E M C B where
  metric := F.metric
  momentum := F.momentum
  position := (F.position.comp X.keep.mulVecLin) + (F.impulse.comp X.C.mulVecLin)
  impulse := (F.impulse.comp X.keepᵀ.mulVecLin) - (F.position.comp X.D.mulVecLin)

theorem exchange_bath (Q P) : (F.exchange X).bath Q P = F.bath (X.q Q P) (X.p Q P) := by
  simp only [exchange, bath, Exchange.q, Exchange.p, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, mulVecLin_apply, map_sub, map_add]
  abel

theorem exchange_lift (h Q π P) :
    (F.exchange X).lift h Q π P = F.lift h (X.q Q P) π (X.p Q P) := by
  simp only [exchange, lift, Exchange.q, Exchange.p, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, mulVecLin_apply, map_sub, map_add]
  abel

theorem exchange_injective (inj : ∀ q p, F.bath q p = 0 → q = 0 ∧ p = 0)
    (Q P) (h : (F.exchange X).bath Q P = 0) : Q = 0 ∧ P = 0 := by
  rw [exchange_bath] at h
  obtain ⟨hq,hp⟩ := inj _ _ h
  simpa [hq, hp, eq_comm] using X.recover Q P

variable [DecidableEq M] [DecidableEq C] [Fintype M] [Fintype C]

/-- Time reversal on the original variables suffices. No parity law for
the quadratic energy is an input. -/
theorem exchange_parity {H : E → ℝ} {b : E} (smooth : ContDiffAt ℝ 2 H b)
    {A : Matrix B B ℝ} {ε : ℝ} (ha : A = ε • (1 - X.O - X.O))
    (inv : ∀ h q π p, ∀ᶠ r in 𝓝 (0 : ℝ),
      H (b + r • F.lift (ε • h) (A *ᵥ q) (-ε • π) (-(Aᵀ *ᵥ p))) =
      H (b + r • F.lift h q π p)) :
    let s := (F.exchange X).even (Variation.hessian H b)
    let o := (F.exchange X).odd (Variation.hessian H b)
    ∀ h Q π P, s.energy (ε • h) (ε • Q) (-ε • π) (-ε • P) +
      o.energy (ε • h) (ε • Q) (-ε • π) (-ε • P) =
      s.energy h Q π P + o.energy h Q π P := by
  apply (F.exchange X).parity smooth ε
  intro h Q π P
  obtain ⟨hq,hp⟩ := X.intertwine ha Q P
  simp only [exchange_lift, ← hq, ← hp]
  exact inv _ _ _ _

end Frame

end FormalizingStuff.CaldeiraLeggettGravity
