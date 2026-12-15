module

public import FormalizingStuff.CaldeiraLeggettGravity.Polynomial
public import FormalizingStuff.CaldeiraLeggettGravity.ADM
import Mathlib.Tactic.Abel

/-! # Polynomial elimination for localized stability

Before choosing polarization frames we can work with the real paired
jet symbol. Clear the kinetic determinant in the variations themselves.
This keeps both the bath and the required gravitational momentum smooth
and compactly supported, even if the inverse kinetic symbol has poles.
-/

@[expose] public section
noncomputable section
open Matrix Filter MeasureTheory
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability

variable {I C J : Type} [Fintype C] [Fintype J] [DecidableEq C]

/-- P and Z insert the momentum and environmental components into the
real paired jets. H is the unprojected local Hessian. -/
structure JetSymbol (J C I : Type) where
  P : Matrix J C Poly
  Z : Matrix J I Poly
  H : Matrix J J ℝ
  sym : Hᵀ = H

namespace JetSymbol
variable (S : JetSymbol J C I)

def G := S.H.map (MvPolynomial.C : ℝ →+* Poly)
def K := S.Pᵀ * S.G * S.P
def R := S.Pᵀ * S.G * S.Z

/-- A polynomial replacement for −K⁻¹R. -/
def shift := -(S.K.adjugate * S.R)
def W := S.K.det • S.Z + S.P * S.shift
def weighted := S.Wᵀ * S.G * S.W
def ev (k : Wave) : Poly →+* ℝ := MvPolynomial.eval k

theorem critical : S.Pᵀ * S.G * S.W = 0 := by
  rw [W, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, shift,
      Matrix.mul_neg, ← Matrix.mul_assoc]
  change S.K.det • S.R + -(S.K * S.K.adjugate * S.R) = 0
  rw [mul_adjugate, Matrix.smul_mul, Matrix.one_mul, add_neg_cancel]

theorem symmetry : S.weightedᵀ = S.weighted := by
  have gt : S.Gᵀ = S.G := by unfold G; rw [← transpose_map, S.sym]
  rw [weighted, transpose_mul, transpose_mul, gt, transpose_transpose, Matrix.mul_assoc]

omit [Fintype C] [Fintype J] [DecidableEq C] in
theorem eval_G (k : Wave) : S.G.map (ev k) = S.H := by
  ext
  simp [G, ev]

theorem eval_W (k : Wave) :
    S.W.map (ev k) = ev k S.K.det • S.Z.map (ev k) + S.P.map (ev k) * S.shift.map (ev k) := by
  unfold W
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul]
  congr 1
  ext
  simp [smul_eq_mul]

theorem eval_weighted (k : Wave) :
    S.weighted.map (ev k) = (S.W.map (ev k))ᵀ * S.H * S.W.map (ev k) := by
  rw [weighted, Matrix.map_mul, Matrix.map_mul, transpose_map, S.eval_G]

theorem eval_critical (k : Wave) :
    (S.P.map (ev k))ᵀ * S.H * S.W.map (ev k) = 0 := by
  rw [← S.eval_G k, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, S.critical]
  ext
  simp

def regular (Ω : Set Wave) := Ω ∩ {k | ev k S.K.det ≠ 0}

theorem regular_open {Ω : Set Wave} (hΩ : IsOpen Ω) : IsOpen (S.regular Ω) :=
  hΩ.inter (isOpen_ne_fun (MvPolynomial.continuous_eval S.K.det) continuous_const)

theorem regular_full {Ω : Set Wave} (hΩ : IsOpen Ω) (p9 : S.K.det ≠ 0) :
    ∀ᵐ k ∂volume.restrict Ω, k ∈ S.regular Ω := by
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    (polynomial_nonzero_ae S.K.det p9).filter_mono (ae_mono Measure.restrict_le_self)]
    with k hk hd
  exact ⟨hk,hd⟩

variable [Fintype I]

theorem weighted_energy (k : Wave) (v : I → ℝ) :
    v ⬝ᵥ S.weighted.map (ev k) *ᵥ v =
      (S.W.map (ev k) *ᵥ v) ⬝ᵥ S.H *ᵥ (S.W.map (ev k) *ᵥ v) := by
  rw [eval_weighted, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, dotProduct_comm]

/-- Combining the bath variation det(K) v and the momentum shift gives
exactly the variation whose energy is represented by weighted. -/
theorem lift (k : Wave) (v : I → ℝ) :
    S.Z.map (ev k) *ᵥ (ev k S.K.det • v) +
      S.P.map (ev k) *ᵥ (S.shift.map (ev k) *ᵥ v) = S.W.map (ev k) *ᵥ v := by
  rw [S.eval_W, add_mulVec, smul_mulVec, mulVec_smul, mulVec_mulVec]

/-- No rationality of an already projected sector is required. -/
def symbol {Ω : Set Wave} (hΩ : IsOpen Ω) (p9 : S.K.det ≠ 0)
    (test : StablePackets (volume.restrict Ω) (S.regular Ω)
      (fun k => S.weighted.map (ev k)) ev) :
    Symbol Ω (fun k => S.weighted.map (ev k)) where
  regular := S.regular Ω
  isOpen := S.regular_open hΩ
  subset := Set.inter_subset_left
  full := S.regular_full hΩ p9
  numerator := S.weighted
  denominator := 1
  nonzero _ _ := by simp
  rational _ _ := by simp [ev]
  symmetric k _ := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, S.symmetry]
  stable := test

end JetSymbol
end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
