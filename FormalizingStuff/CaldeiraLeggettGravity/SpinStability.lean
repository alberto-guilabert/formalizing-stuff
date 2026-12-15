module

public import FormalizingStuff.CaldeiraLeggettGravity.FixedGeometry
public import FormalizingStuff.CaldeiraLeggettGravity.Symmetry
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # From full homogeneous stability to a spin block

The nonlinear velocity equation is solved over all metric momenta. Only
its derivative is restricted to the isotypic component.
-/

@[expose] public section
noncomputable section
open Matrix Filter Topology MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity
open Variation

variable {E U M C B G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One real character integral. The input invariance is tested on the
original static configurations. Projector ranges must still be identified
by representation theory. -/
structure Spin [Group G] [MeasurableSpace G] (μ : Measure G) (H : E → ℝ) (b : E) where
  ρ : G → E ≃L[ℝ] E
  inverse : ∀ g, (ρ g).symm = ρ g⁻¹
  χ : G → ℝ
  real_char : ∀ g, χ g⁻¹ = χ g
  integrable : ∀ x, Integrable (fun g => χ g • ρ g x) μ
  invariant : ∀ g x, ∀ᶠ r in 𝓝 (0 : ℝ), H (b + r • ρ g x) = H (b + r • x)

namespace Spin
variable [Group G] [MeasurableSpace G] {μ : Measure G} {H : E → ℝ} {b : E}
    [CompleteSpace E] (S : Spin μ H b)

def proj := project μ (fun g x => S.ρ g x) S.χ

theorem adjoint [MeasurableInv G] [IsInvInvariant μ] (smooth : ContDiffAt ℝ 2 H b)
    (x y : E) : hessian H b (S.proj x) y = hessian H b x (S.proj y) := by
  refine project_adjoint μ _ _ _ ?_ S.real_char S.integrable x y
  intro g a d
  have inv := polarize_invariance (hessian H b) (symmetric smooth) (S.ρ g)
    (fun v => invariance smooth _ _ (S.invariant g v)) a d
  rw [S.inverse] at inv
  exact inv

/-- Diagonalization of the second variation for a complete list of
components. The projector identities contain no Hamiltonian coefficients. -/
theorem split [MeasurableInv G] [IsInvInvariant μ] {I : Type} [Fintype I]
    (spins : I → Spin μ H b) (smooth : ContDiffAt ℝ 2 H b) (x : E)
    (complete : x = ∑ i, (spins i).proj x)
    (orth : ∀ i j, i ≠ j → (spins i).proj ((spins j).proj x) = 0) :
    deriv (deriv (fun t : ℝ => H (b + t • x))) 0 =
      ∑ i, hessian H b ((spins i).proj x) ((spins i).proj x) := by
  rw [line smooth]
  apply action_split _ _ _ complete
  intro i j hij
  rw [(spins i).adjoint smooth, orth i j hij, map_zero]

end Spin

namespace Frame
variable [Fintype C] [Fintype B] [DecidableEq M] [DecidableEq C] [DecidableEq B]
    (F : Frame E M C B) {H : E → ℝ} {b : E}

def bath (q p : B → ℝ) := F.position q + F.impulse p

/-- The (94) momentum at fixed geometry is a critical tangent in the
sector. Only one of the four parity zeros is needed here. -/
theorem critical (smooth : ContDiffAt ℝ 2 H b)
    (hk : IsUnit (F.even (hessian H b)).K.det) (pq : (F.odd (hessian H b)).πQ = 0)
    (q p : B → ℝ) (u : C → ℝ) :
    hessian H b (F.bath q p + F.momentum (-((F.even (hessian H b)).T *ᵥ p)))
      (F.momentum u) = 0 := by
  let s := F.even (hessian H b)
  have hv := (s.zero_velocity_iff hk (-(s.T *ᵥ p)) p).mpr rfl
  have he := congrArg (fun v => u ⬝ᵥ v) hv
  simp only [dotProduct_add, dotProduct_zero] at he
  have hz : hessian H b (F.momentum u) (F.position q) = 0 := by
    rw [← pairing]
    change u ⬝ᵥ (F.odd (hessian H b)).πQ *ᵥ q = 0
    rw [pq, zero_mulVec, dotProduct_zero]
  rw [symmetric smooth, bath]
  simp only [map_add, hz, zero_add]
  rw [add_comm, ← pairing, ← pairing]
  exact he

variable [Fintype M]

/-- A transfer lemma for the full fixed-geometry stability test.
The embedding and projector conditions concern only linear coordinates. -/
theorem spin_stable [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G}
    [IsInvInvariant μ] [CompleteSpace E] (S : Spin μ H b)
    [Fintype U] [DecidableEq U] (A : (U → ℝ) →ₗ[ℝ] E)
    (smooth : ContDiffAt ℝ 2 H b) (rest : ∀ u, fderiv ℝ H b (A u) = 0)
    (fullK : IsUnit (block (hessian H b) A A).det)
    (hk : IsUnit (F.even (hessian H b)).K.det)
    (parity : let o := F.odd (hessian H b)
              o.hP = 0 ∧ o.πQ = 0 ∧ o.QP = 0 ∧ o.hπ = 0)
    (inside : ∀ q p π, S.proj (F.bath q p + F.momentum π) = F.bath q p + F.momentum π)
    (span : ∀ u, ∃ v, S.proj (A u) = F.momentum v)
    (includeπ : ∀ v, ∃ u, A u = F.momentum v)
    (inj : ∀ q p, F.bath q p = 0 → q = 0 ∧ p = 0)
    (stable : ∀ z ∈ Set.range (fun x : (B → ℝ) × (B → ℝ) => F.bath x.1 x.2),
      z ≠ 0 → FixedPositive H b A.toContinuousLinearMap z) :
    (F.even (hessian H b)).Stable := by
  intro q p hn
  have nz : F.bath q p ≠ 0 := fun he =>
    hn.elim (fun h => h (inj q p he).1) (fun h => h (inj q p he).2)
  let π := -((F.even (hessian H b)).T *ᵥ p)
  obtain ⟨w,hw⟩ := includeπ π
  have crit : ∀ u, hessian H b (F.bath q p + A w) (A u) = 0 := by
    intro u
    obtain ⟨v,hv⟩ := span u
    rw [hw, ← inside q p π, S.adjoint smooth, hv]
    exact F.critical smooth hk parity.2.1 q p v
  have pos := constrained_positive smooth A rest fullK
    (stable _ ⟨(q,p), rfl⟩ nz) w crit
  have hx : F.bath q p + A w = F.lift 0 q π p := by
    rw [hw, bath, lift, map_zero, zero_add]
    abel
  rw [hx] at pos
  have he := F.quadratic _ (symmetric smooth) 0 q π p
  simp only [OddBlocks.energy, parity.1, parity.2.1, parity.2.2.1, parity.2.2.2,
    zero_mulVec, dotProduct_zero, add_zero] at he
  change 0 < (F.even (hessian H b)).energy 0 q π p
  rw [he]
  exact half_pos pos

end Frame
end FormalizingStuff.CaldeiraLeggettGravity
