module

public import FormalizingStuff.CaldeiraLeggettGravity.StationaryFrame
import Mathlib.Tactic.Abel

/-! # Building a localized chart before the parity exchange

The inputs describe the action of the symmetries on raw directions and
their position in the jet space. Both kinetic tests and preservation of
the symmetries after solving the auxiliary equations are derived.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
open Variation JetSymbol Auxiliary

variable {J C I M N B U W : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype M] [Fintype N] [Fintype B] [Fintype U] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq B] [DecidableEq U]
    {G : Type} [Group G] [MeasurableSpace G] [MeasurableInv G] {μ : Measure G}
    [IsInvInvariant μ] {S : JetSymbol J C I} {k : Wave}
    {F : Frame (J → ℝ) M N B} {H : (J → ℝ) → ℝ} {b : J → ℝ}
    {T : (J → ℝ) →ₗ[ℝ] (J → ℝ)} {ε : ℝ} {D : Matrix C U Poly}
    {L : Submodule ℝ (J → ℝ)}

omit [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq U] [DecidableEq C] in
theorem JetSymbol.auxiliary_apply (S : JetSymbol J C I) (D : Matrix C U Poly)
    (k : Wave) (u : U → ℝ) :
    S.auxiliary D k u = S.P.map (ev k) *ᵥ D.map (ev k) *ᵥ u := by
  rw [mulVec_mulVec]
  rfl

omit [Fintype I] in
theorem JetSymbol.full_unit (S : JetSymbol J C I) (k : Wave)
    (entries : S.H = Frame.block (hessian H b) LinearMap.id LinearMap.id)
    (hk : ev k S.K.det ≠ 0) :
    let P := (S.P.map (ev k)).mulVecLin
    IsUnit (Frame.block (hessian H b) P P).det := by
  dsimp only
  have he (R : Matrix J C ℝ) : coordinates R.mulVecLin = R := by
    ext i j
    simp [coordinates, Matrix.mulVec]
  rw [← pullback, ← entries, he, isUnit_iff_ne_zero]
  rw [RingHom.map_det] at hk
  change (S.K.map (ev k)).det ≠ 0 at hk
  rw [K, Matrix.map_mul, Matrix.map_mul, transpose_map, S.eval_G] at hk
  exact hk

/-- A raw sector before the auxiliary equations are solved. Independence
is in the quotient by discarded momenta. All range tests refer to the
original jet insertion. -/
structure Raw (μ : Measure G) (S : JetSymbol J C I) (k : Wave) (D : Matrix C U Poly)
    (L : Submodule ℝ (J → ℝ)) (F : Frame (J → ℝ) M N B) (H : (J → ℝ) → ℝ) (b : J → ℝ)
    (T : (J → ℝ) →ₗ[ℝ] (J → ℝ)) (ε : ℝ) where
  spin : Spin μ H b
  inside : ∀ q p π, spin.proj (F.bath q p + F.momentum π) = F.bath q p + F.momentum π
  auxSpin : ∀ u, ∃ v, spin.proj (S.auxiliary D k u) = S.auxiliary D k v
  span : ∀ u, ∃ v w, spin.proj (S.P.map (ev k) *ᵥ u) = F.momentum v + S.auxiliary D k w
  momentum : ∀ v, ∃ u, S.P.map (ev k) *ᵥ u = F.momentum v
  independent : ∀ v w, F.momentum v = S.auxiliary D k w → v = 0
  env : ∀ q p, ∃ z, S.Z.map (ev k) *ᵥ z = F.bath q p ∧ (z = 0 → q = 0 ∧ p = 0)
  compatible : ∀ h q π p, F.lift h q π p ∈ L
  auxRange : ∀ u, S.auxiliary D k u ∈ L
  A : Matrix B B ℝ
  involution : A * A = 1
  sign : ε = 1 ∨ ε = -1
  reverse : ∀ x, T (T x) = x
  auxTime : ∀ u, ∃ v, T (S.auxiliary D k u) = S.auxiliary D k v
  metric : ∀ h, T (F.metric h) = F.metric (ε • h)
  πtime : ∀ π, T (F.momentum π) = F.momentum (-ε • π)
  bath : ∀ q p, T (F.bath q p) = F.bath (A *ᵥ q) (-(Aᵀ *ᵥ p))

namespace Raw

abbrev corrected (S : JetSymbol J C I) (k : Wave) (D : Matrix C U Poly)
    (F : Frame (J → ℝ) M N B) (H : (J → ℝ) → ℝ) (b : J → ℝ) :=
  F.stationaryFrame (hessian H b) (S.auxiliary D k)

variable (r : Raw μ S k D L F H b T ε)
include r

omit [DecidableEq J] [DecidableEq C] [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
  [MeasurableInv G] [IsInvInvariant μ] in
theorem range (h q π p) : (corrected S k D F H b).lift h q π p ∈ L := by
  rw [corrected, Frame.stationary_lift, eval]
  exact L.add_mem (r.compatible _ _ _ _) (r.auxRange _)

def chart (smooth : ContDiffAt ℝ 2 H b)
    (entries : S.H = Frame.block (hessian H b) LinearMap.id LinearMap.id)
    (full : ev k S.K.det ≠ 0)
    (aux : IsUnit (Frame.block (hessian H b) (S.auxiliary D k) (S.auxiliary D k)).det)
    (inv : ∀ x ∈ L, hessian H b (T x) (T x) = hessian H b x x) :
    Chart μ S k (corrected S k D F H b) H b T ε := by
  let Q := hessian H b
  let A := S.auxiliary D k
  let Y := corrected S k D F H b
  have mom (v) : Y.momentum v = eliminate Q A (F.momentum v) := rfl
  have inside (q p π) : r.spin.proj (Y.bath q p + Y.momentum π) = Y.bath q p + Y.momentum π := by
    rw [mom, show Y.bath q p = eliminate Q A (F.bath q p) from F.stationary_bath _ _ q p,
      ← map_add, r.spin.stationary A smooth aux r.auxSpin, r.inside]
  have span (u) : ∃ v w, r.spin.proj (S.P.map (ev k) *ᵥ u) = Y.momentum v + A w := by
    obtain ⟨v,w,hw⟩ := r.span u
    refine ⟨v, w - correction Q A (F.momentum v), ?_⟩
    rw [hw, mom, eval, map_sub]
    unfold A
    abel
  have cover (v) : ∃ u, S.P.map (ev k) *ᵥ u = Y.momentum v := by
    obtain ⟨u,hu⟩ := r.momentum v
    refine ⟨u + D.map (ev k) *ᵥ correction Q A (F.momentum v), ?_⟩
    rw [mulVec_add, hu, mom, eval, ← auxiliary_apply]
  have kinetic : IsUnit (Frame.block Q Y.momentum Y.momentum).det := by
    apply r.spin.retained A smooth _ _ (S.full_unit k entries full) _ span cover
    · intro v hv
      rw [mom, eval] at hv
      apply r.independent v (-correction Q A (F.momentum v))
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_left hv
    · intro w v
      rw [mom]
      exact Auxiliary.stationary _ _ aux _ _
    · intro v
      simpa only [Frame.bath, map_zero, zero_add] using inside 0 0 v
  have time := Auxiliary.time Q A aux (Variation.symmetric smooth) T r.reverse r.auxTime
    L inv r.auxRange
  refine { spin := r.spin, smooth := smooth, entries := entries, kinetic := kinetic,
           inside := inside, U := U, finite := inferInstance, dec := inferInstance, aux := A,
           auxiliaryK := aux, raw := F, slice := F.stationary_lift _ _, span := span,
           momentum := cover, env := ?_, A := r.A, involution := r.involution, sign := r.sign,
           metric := ?_, πtime := ?_, bath := ?_ }
  · intro q p
    obtain ⟨z,hz,hq⟩ := r.env q p
    refine ⟨z, D.map (ev k) *ᵥ correction Q A (F.bath q p), ?_, hq⟩
    rw [jet, hz, ← auxiliary_apply, corrected, Frame.stationary_bath, eval]
  · intro h
    have hx : F.metric h ∈ L := by simpa [Frame.lift] using r.compatible h 0 0 0
    change T (eliminate Q A (F.metric h)) = eliminate Q A (F.metric _)
    rw [time _ hx, r.metric]
  · intro π
    have hx : F.momentum π ∈ L := by simpa [Frame.lift] using r.compatible 0 0 π 0
    change T (eliminate Q A (F.momentum π)) = eliminate Q A (F.momentum _)
    rw [time _ hx, r.πtime]
  · intro q p
    have hx : F.bath q p ∈ L := by simpa [Frame.bath, Frame.lift] using r.compatible 0 q 0 p
    rw [corrected, Frame.stationary_bath, Frame.stationary_bath, time _ hx, r.bath]

end Raw
open SpatialMomentum

abbrev jetRange (full : Matrix J (W × Fin 2) Poly) (k : Wave) :=
  LinearMap.range (full.map (ev k)).mulVecLin

/-- Reduction from the ADM homogeneous tests and pre-elimination data.
The trace and spin-2 tests are in the homogeneous momentum space.
There is no kinetic assumption on the resulting corrected frame. -/
theorem LocalModel.adm_reduction {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [DecidableEq I] {L : X ≃L[ℝ] Wave} {Ω : Set Wave}
    (D : ADM (J → ℝ) V) (b : J → ℝ) (A : (C → ℝ) →ₗ[ℝ] (J → ℝ))
    (P : DerivativePart J C) (Z : Matrix (J × Fin 2) (I × Fin 2) Poly)
    (e : Coordinates C) (rot : RotationData e D b A)
    (p0 : kineticTest e D b A spinZero) (p2 : kineticTest e D b A spinTwo)
    (model : LocalModel X I C) (a : model.Analysis L Ω (ADMJets D b A P Z))
    (stable : model.P8) (hΩ : IsOpen Ω) (sep : ∀ k ∈ Ω, -k ∉ Ω)
    (μ : Measure G) [IsInvInvariant μ]
    (full : Matrix (J × Fin 2) (W × Fin 2) Poly) (T : Paired J →ₗ[ℝ] Paired J)
    (symm : StaticSymmetry full (ADMJets D b A P Z).H T L Ω) :
    ∀ᵐ k ∂volume.restrict Ω, ∀ {M N B : Type} [Fintype M] [Fintype N] [Fintype B]
      [DecidableEq M] [DecidableEq N] [DecidableEq B] (d : Matrix N M ℝ)
      (F : Frame (Paired J) M N B) ε,
      Raw μ (ADMJets D b A P Z) k (basis e.paired) (jetRange full k) F
        (pairedEnergy D) (doubled b) T ε →
      ∃ Y : Exchange B, ((Raw.corrected (ADMJets D b A P Z) k (basis e.paired) F
        (pairedEnergy D) (doubled b)).exchange Y).Connected (pairedEnergy D) (doubled b) T ε d := by
  let S := ADMJets D b A P Z
  have polynomial := full_polynomial D b A P Z (rot.full p0 p2)
  filter_upwards [model.reduction_all a stable hΩ sep polynomial μ full T symm,
    S.regular_full hΩ polynomial,
    (chart_auxiliaryK D b e A P Z rot p2).filter_mono (ae_mono Measure.restrict_le_self)]
    with k red reg aux
  intro M N B _ _ _ _ _ _ d F ε r
  have entries : S.H = Frame.block (hessian (pairedEnergy D) (doubled b))
      LinearMap.id LinearMap.id := paired_entries D b
  have inv (x) (hx : x ∈ jetRange full k) :
      hessian (pairedEnergy D) (doubled b) (T x) (T x) =
        hessian (pairedEnergy D) (doubled b) x x := by
    obtain ⟨w,hw⟩ := hx
    change full.map (ev k) *ᵥ w = x at hw
    have he := symm.pointwise full S.H T hΩ sep k reg.1 w
    simp only [defect, hw, entries, Frame.pairing, LinearMap.id_apply] at he
    exact sub_eq_zero.mp he
  exact red d _ _ _ ε (r.chart (paired_smooth D).contDiffAt entries reg.2 aux inv) r.range

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
