module

public import FormalizingStuff.CaldeiraLeggettGravity.Sector
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing momentum mixing

Calzada and Bargueño, arXiv:2612.14761v2, §VI.B. The matrix D selects the
canonical coordinates from the full metric vector. The identities hold for
any linear D, including the projection onto the first block in (93).
-/

@[expose] public section
noncomputable section

open Matrix

namespace FormalizingStuff.CaldeiraLeggettGravity

variable {M C B : Type} [Fintype M] [Fintype C] [Fintype B]

theorem symmetric_pairing {A : Matrix B B ℝ} (hA : Aᵀ = A) (x y : B → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  simpa only [hA] using dotProduct_transpose_mulVec A x y

namespace Sector

variable [DecidableEq C] (s : Sector M C B) (D : Matrix C M ℝ)

/-- Coefficient of P in the momentum change (94). -/
def T : Matrix C B ℝ := s.K⁻¹ * s.R

/-- Bath shift. Writing it as a transpose makes the one-form identity explicit. -/
def S : Matrix B M ℝ := s.Tᵀ * D

omit [Fintype M] [Fintype B] in
/-- Equation (93) for a symmetric kinetic block. -/
theorem shift_eq (hK : s.Kᵀ = s.K) : s.S D = s.Rᵀ * s.K⁻¹ * D := by
  rw [S, T, transpose_mul, transpose_nonsing_inv, hK]

/-- Equation (94) as a bijection for fixed h and P. -/
def change (h : M → ℝ) (P : B → ℝ) : ((B → ℝ) × (C → ℝ)) ≃ ((B → ℝ) × (C → ℝ)) where
  toFun z := (z.1 - s.S D *ᵥ h, z.2 + s.T *ᵥ P)
  invFun z := (z.1 + s.S D *ᵥ h, z.2 - s.T *ᵥ P)
  left_inv z := by simp
  right_inv z := by simp

/-- Equation (95), evaluated on arbitrary coordinate increments. -/
theorem oneForm (π : C → ℝ) (P : B → ℝ) (dh : M → ℝ) (dQ : B → ℝ) :
    π ⬝ᵥ D *ᵥ dh + P ⬝ᵥ dQ =
      (π + s.T *ᵥ P) ⬝ᵥ D *ᵥ dh + P ⬝ᵥ (dQ - s.S D *ᵥ dh) := by
  rw [S, ← mulVec_mulVec, add_dotProduct, dotProduct_sub,
    dotProduct_transpose_mulVec, dotProduct_comm (s.T *ᵥ P)]
  ring

/-- The transformed blocks in (96)–(97). -/
def reduced : Sector M C B where
  K := s.K
  V := s.V + s.L * s.S D + (s.S D)ᵀ * s.Lᵀ + (s.S D)ᵀ * s.EQ * s.S D
  L := s.L + (s.S D)ᵀ * s.EQ
  R := 0
  EQ := s.EQ
  EP := s.EP - s.Rᵀ * s.T

omit [Fintype M] in
theorem kinetic_shift (hdet : IsUnit s.K.det) (P : B → ℝ) :
    s.K *ᵥ s.T *ᵥ P = s.R *ᵥ P := by
  rw [mulVec_mulVec, T, mul_nonsing_inv_cancel_left _ _ hdet]

/-- Substituting (94) into (92) gives (96). The kinetic block can be indefinite. -/
theorem energy_change (hK : s.Kᵀ = s.K) (hdet : IsUnit s.K.det) (hQ : s.EQᵀ = s.EQ)
    (h : M → ℝ) (Q : B → ℝ) (π : C → ℝ) (P : B → ℝ) :
    s.energy h Q π P =
      (s.reduced D).energy h (s.change D h P (Q, π)).1 (s.change D h P (Q, π)).2 P := by
  suffices aux : ∀ Y, s.energy h (Y + s.S D *ᵥ h) π P =
      (s.reduced D).energy h Y (π + s.T *ᵥ P) P by
    simpa [change] using aux (Q - s.S D *ᵥ h)
  intro Y
  simp only [energy, reduced, add_mulVec, sub_mulVec, ← mulVec_mulVec,
    mulVec_add, zero_mulVec, add_dotProduct, dotProduct_add, dotProduct_sub,
    dotProduct_zero, dotProduct_transpose_mulVec, s.kinetic_shift hdet]
  rw [symmetric_pairing hK (s.T *ᵥ P) π,
    s.kinetic_shift hdet, symmetric_pairing hQ Y (s.S D *ᵥ h),
    dotProduct_comm (s.EQ *ᵥ Y), dotProduct_comm (s.EQ *ᵥ s.S D *ᵥ h),
    dotProduct_comm (s.Lᵀ *ᵥ h), dotProduct_transpose_mulVec]
  ring

omit [Fintype M] in
/-- Equation (98). Setting the canonical velocity to zero fixes the momentum. -/
theorem zero_velocity_iff (hdet : IsUnit s.K.det) (π : C → ℝ) (P : B → ℝ) :
    s.K *ᵥ π + s.R *ᵥ P = 0 ↔ π = -(s.T *ᵥ P) := by
  constructor
  · intro hv
    have h := congrArg (fun v => s.K⁻¹ *ᵥ v) hv
    simp only [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec,
      mulVec_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  · rintro rfl
    rw [mulVec_neg, s.kinetic_shift hdet, neg_add_cancel]

/-- Equation (99) with the fixed velocity condition imposed in the original variables. -/
theorem fixed_energy (hK : s.Kᵀ = s.K) (hdet : IsUnit s.K.det) (hQ : s.EQᵀ = s.EQ)
    (Q P : B → ℝ) :
    s.energy 0 Q (-(s.T *ᵥ P)) P =
      (Q ⬝ᵥ s.EQ *ᵥ Q) / 2 + (P ⬝ᵥ (s.reduced D).EP *ᵥ P) / 2 := by
  rw [s.energy_change D hK hdet hQ]
  simp [change, reduced, energy]

/-- The sector-level positivity assumption at fixed geometry.
For localized modes this hypothesis applies pointwise at admissible wavevectors. -/
def Stable : Prop :=
  ∀ Q P : B → ℝ, Q ≠ 0 ∨ P ≠ 0 → 0 < s.energy 0 Q (-(s.T *ᵥ P)) P

/-- Equation (100) follows by testing the two independent bath subspaces. -/
theorem bath_posDef (hK : s.Kᵀ = s.K) (hdet : IsUnit s.K.det)
    (hQ : s.EQᵀ = s.EQ) (hP : s.EPᵀ = s.EP) (stable : s.Stable) :
    s.EQ.PosDef ∧ (s.reduced D).EP.PosDef := by
  have hs : (s.reduced D).EPᵀ = (s.reduced D).EP := by
    simp only [reduced, T, transpose_sub, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hK, hP, Matrix.mul_assoc]
  constructor
  · apply PosDef.of_dotProduct_mulVec_pos (by simpa [IsHermitian] using hQ)
    intro Q hne
    have h := stable Q 0 (.inl hne)
    rw [s.fixed_energy D hK hdet hQ] at h
    simpa using (show 0 < Q ⬝ᵥ s.EQ *ᵥ Q by
      simp at h
      linarith)
  · apply PosDef.of_dotProduct_mulVec_pos (by simpa [IsHermitian] using hs)
    intro P hne
    have h := stable 0 P (.inr hne)
    rw [s.fixed_energy D hK hdet hQ] at h
    simpa using (show 0 < P ⬝ᵥ (s.reduced D).EP *ᵥ P by
      simp at h
      linarith)

end Sector
end FormalizingStuff.CaldeiraLeggettGravity
