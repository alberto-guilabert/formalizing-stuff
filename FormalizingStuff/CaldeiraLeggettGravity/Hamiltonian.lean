module

public import FormalizingStuff.CaldeiraLeggettGravity.Modes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The finite-sector Caldeira–Leggett Hamiltonian

Calzada and Bargueño, arXiv:2612.14761v2, §VI.D. The starting Hamiltonian
is (92). The configuration h is kept in its original coordinates throughout.
-/

@[expose] public section
noncomputable section

open Matrix

namespace FormalizingStuff.CaldeiraLeggettGravity

variable {M C B : Type} [Fintype M] [Fintype C] [Fintype B] [DecidableEq B]

namespace BathModes

variable {EQ EP : Matrix B B ℝ} (m : BathModes EQ EP)

/-- The bath contribution in (105), with a the vector of projections Cᵀh. -/
def displacedEnergy (a x p : B → ℝ) : ℝ :=
  (∑ i, (p i ^ 2 + m.ω i ^ 2 * (x i - a i / m.ω i ^ 2) ^ 2)) / 2

theorem complete_squares (a x p : B → ℝ) :
    (∑ i, (p i ^ 2 + m.ω i ^ 2 * x i ^ 2)) / 2 - a ⬝ᵥ x =
      m.displacedEnergy a x p - (a ⬝ᵥ m.invSquares *ᵥ a) / 2 := by
  simp only [displacedEnergy, invSquares, dotProduct, mulVec_diagonal,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := (m.positive i).ne'
  field_simp
  ring

end BathModes

namespace Sector

variable [DecidableEq C] (s : Sector M C B) (D : Matrix C M ℝ)
    (m : BathModes s.EQ (s.reduced D).EP)

/-- Equation (104). The sign gives an interaction of the form −hᵀCx. -/
def coupling : Matrix M B ℝ := -((s.reduced D).L * m.U)

/-- The corrected metric Hessian minus the static bath response, (106)–(107). -/
def effectiveV : Matrix M M ℝ := s.V - s.L * s.EQ⁻¹ * s.Lᵀ

omit [Fintype M] in
/-- Both expressions for the effective potential in (107) agree. -/
theorem effectiveV_eq (hq : s.EQ.PosDef) :
    s.effectiveV = (s.reduced D).V -
      s.coupling D m * m.invSquares * (s.coupling D m)ᵀ := by
  have hQ : s.EQᵀ = s.EQ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hq.isHermitian.eq
  have hdet := s.EQ.isUnit_iff_isUnit_det.mp hq.isUnit
  have response : s.coupling D m * m.invSquares * (s.coupling D m)ᵀ =
      (s.reduced D).L * s.EQ⁻¹ * (s.reduced D).Lᵀ := by
    rw [← m.response]
    simp only [coupling, transpose_neg, transpose_mul, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [response]
  simp only [effectiveV, reduced, transpose_add, transpose_mul, transpose_transpose,
    hQ, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    s.EQ.mul_nonsing_inv_cancel_left _ hdet, s.EQ.nonsing_inv_mul_cancel_left _ hdet]
  abel

/-- Equation (105) with K denoting the corrected inverse effective mass (106). -/
def clEnergy (h : M → ℝ) (πNew : C → ℝ) (x p : B → ℝ) : ℝ :=
  (πNew ⬝ᵥ s.K *ᵥ πNew) / 2 + (h ⬝ᵥ s.effectiveV *ᵥ h) / 2 +
    m.displacedEnergy ((s.coupling D m)ᵀ *ᵥ h) x p

/-- Equations (103)–(105) after the momentum shift. -/
theorem reduced_energy_eq_cl (hq : s.EQ.PosDef)
    (h : M → ℝ) (πNew : C → ℝ) (x p : B → ℝ) :
    (s.reduced D).energy h (m.U *ᵥ x) πNew (m.W *ᵥ p) = s.clEnergy D m h πNew x p := by
  let a := (s.coupling D m)ᵀ *ᵥ h
  have interaction : h ⬝ᵥ (s.reduced D).L *ᵥ m.U *ᵥ x = -(a ⬝ᵥ x) := by
    dsimp only [a, coupling]
    rw [dotProduct_comm _ x, dotProduct_transpose_mulVec, neg_mulVec, dotProduct_neg,
      neg_neg, mulVec_mulVec]
  have static : h ⬝ᵥ s.effectiveV *ᵥ h =
      h ⬝ᵥ (s.reduced D).V *ᵥ h - a ⬝ᵥ m.invSquares *ᵥ a := by
    rw [s.effectiveV_eq D m hq, sub_mulVec, dotProduct_sub,
      ← mulVec_mulVec, ← mulVec_mulVec]
    unfold a
    rw [dotProduct_comm ((s.coupling D m)ᵀ *ᵥ h), dotProduct_transpose_mulVec]
  have bath := m.energy x p
  have squares := m.complete_squares a x p
  unfold clEnergy energy
  rw [interaction, static]
  change (πNew ⬝ᵥ s.K *ᵥ πNew) / 2 + _ + _ + πNew ⬝ᵥ (0 : Matrix C B ℝ) *ᵥ (m.W *ᵥ p) +
    ((m.U *ᵥ x) ⬝ᵥ s.EQ *ᵥ m.U *ᵥ x) / 2 + _ = _
  rw [zero_mulVec, dotProduct_zero]
  linarith only [bath, squares]

/-- Pull (105) back to arbitrary original phase-space data using (94) and
the inverse of (102). This equality holds for every h, Q, π and P. -/
theorem energy_eq_cl (hK : s.Kᵀ = s.K) (hdet : IsUnit s.K.det) (hq : s.EQ.PosDef)
    (h : M → ℝ) (Q : B → ℝ) (π : C → ℝ) (P : B → ℝ) :
    s.energy h Q π P = s.clEnergy D m h (π + s.T *ᵥ P)
      (m.Wᵀ *ᵥ (Q - s.S D *ᵥ h)) (m.Uᵀ *ᵥ P) := by
  have hQ : s.EQᵀ = s.EQ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hq.isHermitian.eq
  rw [s.energy_change D hK hdet hQ, ← s.reduced_energy_eq_cl D m hq,
    mulVec_mulVec, m.right_dual, one_mulVec, mulVec_mulVec, m.right_dual_transpose, one_mulVec]
  rfl

/-- Finite-sector reduction, (92)–(107). The same modes work at every
phase-space point and preserve the one-form for every displacement.
Here D selects the canonical part of h. The assumptions are the symmetries
of the kinetic and bath blocks, nonsingularity of K and sector stability. -/
theorem canonical_reduction (hK : s.Kᵀ = s.K) (hdet : IsUnit s.K.det)
    (hQ : s.EQᵀ = s.EQ) (hP : s.EPᵀ = s.EP) (stable : s.Stable) :
    ∃ modes : BathModes s.EQ (s.reduced D).EP,
      (∀ h Q π P, s.energy h Q π P = s.clEnergy D modes h (π + s.T *ᵥ P)
        (modes.Wᵀ *ᵥ (Q - s.S D *ᵥ h)) (modes.Uᵀ *ᵥ P)) ∧
      (∀ π P dh dQ, π ⬝ᵥ D *ᵥ dh + P ⬝ᵥ dQ =
        (π + s.T *ᵥ P) ⬝ᵥ D *ᵥ dh +
          (modes.Uᵀ *ᵥ P) ⬝ᵥ modes.Wᵀ *ᵥ (dQ - s.S D *ᵥ dh)) := by
  obtain ⟨hq, hp⟩ := s.bath_posDef D hK hdet hQ hP stable
  obtain ⟨modes⟩ := BathModes.exists_of_posDef hq hp
  refine ⟨modes, s.energy_eq_cl D modes hK hdet hq, ?_⟩
  intro π P dh dQ
  rw [s.oneForm D, ← modes.oneForm (modes.Uᵀ *ᵥ P) (modes.Wᵀ *ᵥ (dQ - s.S D *ᵥ dh)),
    mulVec_mulVec, modes.right_dual_transpose, mulVec_mulVec, modes.right_dual,
    one_mulVec, one_mulVec]

end Sector
end FormalizingStuff.CaldeiraLeggettGravity
