module

public import FormalizingStuff.CaldeiraLeggettGravity.Variation
import Mathlib.Tactic.Ring

/-! # Constructing (87) from the second derivative

The four maps insert variations into the original variables. They may
include all derivative symbols and the polarization frame. There is no
input matrix, or equality of the quadratic form with a block expression.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity

structure Frame (E M C B : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  metric : (M → ℝ) →ₗ[ℝ] E
  position : (B → ℝ) →ₗ[ℝ] E
  momentum : (C → ℝ) →ₗ[ℝ] E
  impulse : (B → ℝ) →ₗ[ℝ] E

namespace Frame
variable {E M C B I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lift (F : Frame E M C B) (h : M → ℝ) (q : B → ℝ) (π : C → ℝ) (p : B → ℝ) :=
  F.metric h + F.position q + F.momentum π + F.impulse p

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (G : E →L[ℝ] E →L[ℝ] ℝ)

def block (A : (I → ℝ) →ₗ[ℝ] E) (B : (J → ℝ) →ₗ[ℝ] E) : Matrix I J ℝ :=
  Matrix.of fun i j => G (A (Pi.single i 1)) (B (Pi.single j 1))

private theorem expand (A : (I → ℝ) →ₗ[ℝ] E) (x : I → ℝ) :
    A x = ∑ i, x i • A (Pi.single i 1) := by
  simp_rw [← map_smul, ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

theorem pairing (A : (I → ℝ) →ₗ[ℝ] E) (B : (J → ℝ) →ₗ[ℝ] E) (x : I → ℝ) (y : J → ℝ) :
    x ⬝ᵥ block G A B *ᵥ y = G (A x) (B y) := by
  rw [expand A x, expand B y, map_sum G, sum_apply]
  simp only [block, mulVec, dotProduct, of_apply, map_sum, map_smul,
    smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [Fintype I] in
theorem symmetric_block (sym : ∀ v w, G v w = G w v) (A : (I → ℝ) →ₗ[ℝ] E) :
    (block G A A)ᵀ = block G A A := Matrix.ext fun _ _ => sym _ _

variable [DecidableEq M] [DecidableEq C] [DecidableEq B] (F : Frame E M C B)

def even : Sector M C B where
  K := block G F.momentum F.momentum
  V := block G F.metric F.metric
  L := block G F.metric F.position
  R := block G F.momentum F.impulse
  EQ := block G F.position F.position
  EP := block G F.impulse F.impulse

def odd : OddBlocks M C B where
  hP := block G F.metric F.impulse
  πQ := block G F.momentum F.position
  QP := block G F.position F.impulse
  hπ := block G F.metric F.momentum

variable [Fintype M] [Fintype C] [Fintype B]

theorem quadratic (sym : ∀ v w, G v w = G w v) (h q π p) :
    (F.even G).energy h q π p + (F.odd G).energy h q π p =
      G (F.lift h q π p) (F.lift h q π p) / 2 := by
  simp only [even, odd, Sector.energy, OddBlocks.energy, pairing, lift,
    map_add, add_apply]
  rw [sym (F.position q) (F.metric h), sym (F.momentum π) (F.metric h),
    sym (F.impulse p) (F.metric h), sym (F.position q) (F.momentum π),
    sym (F.impulse p) (F.position q), sym (F.impulse p) (F.momentum π)]
  ring

/-- The quadratic Hamiltonian is *computed* from a nonlinear energy. -/
theorem second_energy {H : E → ℝ} {b : E} (smooth : ContDiffAt ℝ 2 H b) (h q π p) :
    (F.even (Variation.hessian H b)).energy h q π p +
      (F.odd (Variation.hessian H b)).energy h q π p =
    deriv (deriv (fun r : ℝ => H (b + r • F.lift h q π p))) 0 / 2 := by
  rw [Variation.line smooth, F.quadratic _ (Variation.symmetric smooth)]

/-- Equality of static energies on the original straight-line variations
implies off-shell time parity of all the extracted blocks. -/
theorem parity {H : E → ℝ} {b : E} (smooth : ContDiffAt ℝ 2 H b) (ε : ℝ)
    (inv : ∀ h q π p, ∀ᶠ r in 𝓝 (0 : ℝ),
      H (b + r • F.lift (ε • h) (ε • q) (-ε • π) (-ε • p)) =
      H (b + r • F.lift h q π p)) :
    let s := F.even (Variation.hessian H b)
    let o := F.odd (Variation.hessian H b)
    ∀ h q π p, s.energy (ε • h) (ε • q) (-ε • π) (-ε • p) +
      o.energy (ε • h) (ε • q) (-ε • π) (-ε • p) =
      s.energy h q π p + o.energy h q π p := by
  intro s o h q π p
  dsimp only [s,o]
  rw [F.quadratic _ (Variation.symmetric smooth), F.quadratic _ (Variation.symmetric smooth),
    Variation.invariance smooth _ _ (inv h q π p)]

end Frame
end FormalizingStuff.CaldeiraLeggettGravity
