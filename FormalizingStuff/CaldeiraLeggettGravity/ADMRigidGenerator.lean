module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMCharge
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Tactic.NormNum

/-! # The constant spatial translation generator in the argument for (42)

The generator identification cited in §IV.B is a physical premise.
It is enough to test its defining Hamiltonian identity at the background,
against smooth compactly supported canonical variations. No boundary
value of a charge on an infinite homogeneous space is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped SchwartzMap ContDiff
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability

variable {B : Type} {d : ℕ}

/-- A compact test with any prescribed spatial integral in the canonical
directions. Multiplier coordinates are absent. -/
theorem compact_canonical_test (u : State B) :
    ∃ f : Canon B → 𝓢(Wave, ℝ), (∀ i, HasCompactSupport ⇑(f i)) ∧
      ∀ i, (∫ y, testField f y (.inr i)) = u (.inr i) := by
  let b : ContDiffBump (0 : Wave) := ⟨1,2,one_pos,by norm_num⟩
  let g := b.normed volume
  have hc : HasCompactSupport g := b.hasCompactSupport_normed
  have hs : ContDiff ℝ ∞ g := b.contDiff_normed
  have supp (i : Canon B) : HasCompactSupport (fun y => g y * u (.inr i)) :=
    hc.mul_right (f' := fun _ => u (.inr i))
  refine ⟨fun i => (supp i).toSchwartzMap (hs.mul contDiff_const), supp, ?_⟩
  intro i
  change (∫ y, g y * u (.inr i)) = _
  rw [integral_mul_const, show (∫ y, g y) = 1 from b.integral_normed, one_mul]

variable [Fintype B] (K : CanonJets B d → ℝ) (x : State B)

/-- Weak Hamiltonian identity for an integrated constraint and a supplied
field velocity. The sign convention agrees with the kinetic term of (9). -/
def GeneratesAt (v : Wave → State B) : Prop :=
  ∀ f : Canon B → 𝓢(Wave, ℝ), (∀ i, HasCompactSupport ⇑(f i)) →
    HasDerivAt (relativeCharge K x f)
      (∫ y, theta B (testField f y) (v y) - theta B (v y) (testField f y)) 0

/-- At the homogeneous field, a vanishing Hamiltonian vector field on
compact tests is equivalent to the vanishing zero-order row. -/
theorem generates_zero_iff (smooth : ContDiff ℝ 2 K) :
    GeneratesAt K x 0 ↔ ∀ u, euler K (fun _ => x) 0 u = 0 := by
  constructor
  · intro gen u
    obtain ⟨f,supp,mean⟩ := compact_canonical_test u
    have e := (relativeCharge_derivative K smooth x f).unique (gen f supp)
    have j : canonicalJet (constantJet d (fun i => ∫ y, testField f y i)) =
        canonicalJet (constantJet d u) := by
      funext ⟨i,a⟩
      change (if a = 0 then ∫ y, testField f y (.inr i) else 0) =
        if a = 0 then u (.inr i) else 0
      rw [mean]
    rw [euler_constant, j] at e
    rw [euler_constant]
    simpa using e
  · intro row f _
    simpa [row] using relativeCharge_derivative K smooth x f

/-- The paper's generator law restricted to the three constant translation
directions at one homogeneous configuration. -/
def RigidGenerator (H : Fin 4 → CanonJets B d → ℝ) (x : State B) : Prop :=
  ∀ k : Fin 3, GeneratesAt (H k.succ) x (translation k (fun _ => x))

theorem momentum_of_rigid_generator (H : Fin 4 → CanonJets B d → ℝ)
    (smooth : ∀ i, ContDiff ℝ 2 (H i)) (gen : RigidGenerator H x)
    (k : Fin 3) (u : State B) : euler (H k.succ) (fun _ => x) 0 u = 0 := by
  have fixed : translation k (fun _ => x) = 0 := by
    funext y
    simp [translation]
  exact (generates_zero_iff _ x (smooth k.succ)).mp (fixed ▸ gen k) u

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
