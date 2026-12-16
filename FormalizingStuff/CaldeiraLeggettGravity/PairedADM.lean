module

public import FormalizingStuff.CaldeiraLeggettGravity.ZeroFrequency
public import FormalizingStuff.CaldeiraLeggettGravity.LocalizedReduction
import Mathlib.Tactic.FinCases

/-! # The auxiliary block in the doubled ADM jet space

The sum of two copies of the nonlinear density is a representative
for the paired Hessian. Only its second derivative is used.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
open Variation SpatialMomentum JetSymbol

abbrev Paired (J : Type) := J × Fin 2 → ℝ

variable {J C I V : Type} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

def component (r : Fin 2) : Paired J →ₗ[ℝ] (J → ℝ) where
  toFun x j := x (j,r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def doubled (b : J → ℝ) : Paired J := fun p => b p.1

def pairedEnergy (D : ADM (J → ℝ) V) (x : Paired J) :=
  D.energy (component 0 x) + D.energy (component 1 x)

variable (D : ADM (J → ℝ) V) (b : J → ℝ)

omit [DecidableEq J] in
theorem paired_smooth : ContDiff ℝ 2 (pairedEnergy D) := by
  have c (i : Fin 2) : ContDiff ℝ 2 (component i : Paired J → J → ℝ) :=
    (component (J := J) i).toContinuousLinearMap.contDiff
  exact (D.smooth.comp (c 0)).add (D.smooth.comp (c 1))

omit [DecidableEq J] in
theorem paired_first (x v : Paired J) :
    fderiv ℝ (pairedEnergy D) x v =
      fderiv ℝ D.energy (component 0 x) (component 0 v) +
      fderiv ℝ D.energy (component 1 x) (component 1 v) := by
  have d (r : Fin 2) := ((D.smooth.differentiable (by norm_num)) (component r x)).hasFDerivAt.comp
    x (component r).toContinuousLinearMap.hasFDerivAt
  exact congrArg (fun L : Paired J →L[ℝ] ℝ => L v) ((d 0).add (d 1)).fderiv

omit [DecidableEq J] in
theorem paired_second (u v : Paired J) :
    hessian (pairedEnergy D) (doubled b) u v =
      hessian D.energy b (component 0 u) (component 0 v) +
      hessian D.energy b (component 1 u) (component 1 v) := by
  have hd : HasDerivAt (fun t : ℝ => doubled b + t • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (doubled b)
  have d := (derivative_covector (paired_smooth D).contDiffAt
    (b := doubled b) (by simp) hd).clm_apply (hasDerivAt_const (0 : ℝ) v)
  rw [map_zero, add_zero] at d
  have dc (r : Fin 2) : HasDerivAt (fun t : ℝ =>
      fderiv ℝ D.energy (component r (doubled b + t • u)) (component r v))
      (hessian D.energy b (component r u) (component r v)) 0 := by
    have h := (derivative_covector D.smooth.contDiffAt (b := b)
      (by simp [component, doubled]) ((component r).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hd)
      ).clm_apply (hasDerivAt_const (0 : ℝ) (component r v))
    rw [map_zero, add_zero] at h
    exact h
  simp only [paired_first] at d
  exact d.unique ((dc 0).fun_add (dc 1))

theorem paired_entries :
    copies (Frame.block (hessian D.energy b) LinearMap.id LinearMap.id) =
    Frame.block (hessian (pairedEnergy D) (doubled b)) LinearMap.id LinearMap.id := by
  have h (r s : Fin 2) (i : J) : component r (Pi.single (i,s) 1) =
      if r = s then Pi.single i 1 else (0 : J → ℝ) := by
    funext j
    by_cases he : r = s <;> simp [component, Pi.single_apply, he]
  ext ⟨i,r⟩ ⟨j,s⟩
  fin_cases r <;> fin_cases s <;>
    simp [Frame.block, copies, kroneckerMap_apply, paired_second, h]

variable [Fintype C] [DecidableEq C]

namespace JetSymbol
variable (S : JetSymbol J C I)

def auxiliary {U : Type} [Fintype U] (B : Matrix C U Poly) (k : Wave) :=
  (S.P.map (ev k) * B.map (ev k)).mulVecLin

omit [DecidableEq C] in
/-- Equality with exactly the pullback tested by Chart.auxiliaryK. -/
theorem auxiliary_block {U : Type} [Fintype U] [DecidableEq U]
    (B : Matrix C U Poly) (k : Wave)
    (G : (J → ℝ) →L[ℝ] (J → ℝ) →L[ℝ] ℝ)
    (entries : S.H = Frame.block G LinearMap.id LinearMap.id) :
    Frame.block G (S.auxiliary B k) (S.auxiliary B k) =
      (B.map (ev k))ᵀ * S.K.map (ev k) * B.map (ev k) := by
  have h (N : Matrix J U ℝ) : coordinates N.mulVecLin = N := by
    ext i j
    simp [coordinates, Matrix.mulVec]
  rw [← pullback, ← entries, auxiliary, h, K, Matrix.map_mul, Matrix.map_mul,
    transpose_map, S.eval_G, transpose_mul]
  simp only [Matrix.mul_assoc]

end JetSymbol

variable (e : Coordinates C) (A : (C → ℝ) →ₗ[ℝ] (J → ℝ))
    (P : DerivativePart J C) (Z : Matrix (J × Fin 2) (I × Fin 2) Poly)
    {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G}
    [IsInvInvariant μ]

theorem chart_auxiliaryK (rot : RotationData e D b A)
    (frames : MomentumFrames μ D.energy b A) (p9 : frames.P9) :
    ∀ᵐ k : Wave,
      let aux := (ADMJets D b A P Z).auxiliary (basis e.paired) k
      IsUnit (Frame.block (hessian (pairedEnergy D) (doubled b)) aux aux).det := by
  filter_upwards [auxiliary_regular D b A P Z e rot frames p9] with k hk
  dsimp only
  rw [JetSymbol.auxiliary_block _ _ _ _ (paired_entries D b)]
  exact hk

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
