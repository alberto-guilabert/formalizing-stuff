module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time parity in a single real sector

Calzada and Bargueño, arXiv:2612.14761v2, §VI.A. We start in the parity
basis of (90), taking off-shell invariance of the sector as a hypothesis.
The indices M, C, B label all metric coordinates, canonical metric pairs,
and bath pairs respectively. They may be empty.
-/

@[expose] public section
noncomputable section

open Matrix

namespace FormalizingStuff.CaldeiraLeggettGravity

/-- The six blocks in (92). K and V include the corrections in (87). -/
structure Sector (M C B : Type) where
  K : Matrix C C ℝ
  V : Matrix M M ℝ
  L : Matrix M B ℝ
  R : Matrix C B ℝ
  EQ : Matrix B B ℝ
  EP : Matrix B B ℝ

/-- Mixed coefficients after combining each term with its transpose.
The metric position-momentum block already vanishes in (87). -/
structure OddBlocks (M C B : Type) where
  hP : Matrix M B ℝ
  πQ : Matrix C B ℝ
  QP : Matrix B B ℝ
  hπ : Matrix M C ℝ

variable {M C B : Type} [Fintype M] [Fintype C] [Fintype B]

/-- The even part of (87), written as in (92). -/
def Sector.energy (s : Sector M C B) (h : M → ℝ) (Q : B → ℝ) (π : C → ℝ) (P : B → ℝ) : ℝ :=
  (π ⬝ᵥ s.K *ᵥ π) / 2 + (h ⬝ᵥ s.V *ᵥ h) / 2 +
    h ⬝ᵥ s.L *ᵥ Q + π ⬝ᵥ s.R *ᵥ P +
    (Q ⬝ᵥ s.EQ *ᵥ Q) / 2 + (P ⬝ᵥ s.EP *ᵥ P) / 2

def OddBlocks.energy (o : OddBlocks M C B) (h : M → ℝ) (Q : B → ℝ)
    (π : C → ℝ) (P : B → ℝ) : ℝ :=
  h ⬝ᵥ o.hP *ᵥ P + π ⬝ᵥ o.πQ *ᵥ Q + Q ⬝ᵥ o.QP *ᵥ P + h ⬝ᵥ o.hπ *ᵥ π

private theorem matrix_zero_of_pairings {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (hz : ∀ x y, x ⬝ᵥ A *ᵥ y = 0) : A = 0 := by
  classical
  apply Matrix.ext
  intro i j
  have hij := hz (Pi.single i 1) (Pi.single j 1)
  rw [single_one_dotProduct, mulVec_apply, dotProduct_single_one] at hij
  exact hij

/-- In either parity convention (90), invariance for all independent inputs
is equivalent to the block restrictions (91), including the absence of hπ. -/
theorem timeReversal_iff (s : Sector M C B) (o : OddBlocks M C B)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (∀ h Q π P, s.energy (ε • h) (ε • Q) (-ε • π) (-ε • P) +
      o.energy (ε • h) (ε • Q) (-ε • π) (-ε • P) =
      s.energy h Q π P + o.energy h Q π P) ↔
    o.hP = 0 ∧ o.πQ = 0 ∧ o.QP = 0 ∧ o.hπ = 0 := by
  have flip (h Q π P) :
      s.energy (ε • h) (ε • Q) (-ε • π) (-ε • P) +
        o.energy (ε • h) (ε • Q) (-ε • π) (-ε • P) =
      s.energy h Q π P - o.energy h Q π P := by
    rcases hε with rfl | rfl <;>
      simp only [Sector.energy, OddBlocks.energy, neg_smul, one_smul, neg_neg,
        mulVec_neg, neg_dotProduct, dotProduct_neg] <;> ring
  constructor
  · intro inv
    have hz (h Q π P) : o.energy h Q π P = 0 := by
      have heq := inv h Q π P
      rw [flip] at heq
      linarith only [heq]
    refine ⟨matrix_zero_of_pairings _ ?_, matrix_zero_of_pairings _ ?_,
      matrix_zero_of_pairings _ ?_, matrix_zero_of_pairings _ ?_⟩
    · intro h P
      simpa [OddBlocks.energy] using hz h 0 0 P
    · intro π Q
      simpa [OddBlocks.energy] using hz 0 Q π 0
    · intro Q P
      simpa [OddBlocks.energy] using hz 0 Q 0 P
    · intro h π
      simpa [OddBlocks.energy] using hz h 0 π 0
  · rintro ⟨hp, pq, qp, hπ⟩ h Q π P
    rw [flip]
    simp [OddBlocks.energy, hp, pq, qp, hπ]

end FormalizingStuff.CaldeiraLeggettGravity
