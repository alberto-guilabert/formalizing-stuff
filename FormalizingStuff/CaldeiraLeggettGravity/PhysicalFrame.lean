module

public import FormalizingStuff.CaldeiraLeggettGravity.RetainedMomentum
public import FormalizingStuff.CaldeiraLeggettGravity.ActionSymmetry

/-! # Assembling the frame from the original amplitudes

Momentum directions are constructed from the spatial projector.
The canonical bath law is tested before elimination and before choosing
coordinates in which reversal acts by signs.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability
open Variation JetSymbol SpatialMomentum

variable {J C I M B G : Type} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
    [Fintype I] [Fintype B] [DecidableEq B]
    [Group G] [MeasurableSpace G] {μ : Measure G}
    {S : JetSymbol J (C × Fin 2) I} {k : Wave} {e : Coordinates C} {s : Projection e k}
    {L : Submodule ℝ (J → ℝ)} {H : (J → ℝ) → ℝ} {b : J → ℝ}
    {T : (J → ℝ) →ₗ[ℝ] (J → ℝ)} {ε : ℝ}

/-- The remaining coordinate choices. In particular no gravitational
momentum columns or inverses occur in this input. -/
structure Layout (J I M B : Type) where
  metric : (M → ℝ) →ₗ[ℝ] (J → ℝ)
  q : (B → ℝ) →ₗ[ℝ] (I → ℝ)
  p : (B → ℝ) →ₗ[ℝ] (I → ℝ)

def Layout.frame (a : Layout J I M B) (S : JetSymbol J (C × Fin 2) I) (s : Projection e k) :
    Frame (J → ℝ) M s.Index B where
  metric := a.metric
  position := (S.Z.map (ev k)).mulVecLin.comp a.q
  impulse := (S.Z.map (ev k)).mulVecLin.comp a.p
  momentum := (S.P.map (ev k)).mulVecLin.comp s.insert

/-- The representation, the inclusion of the three families of columns
and the signed one-form test. The four bath blocks are unrestricted. -/
structure Layout.Tests (a : Layout J I M B) (μ : Measure G) (S : JetSymbol J (C × Fin 2) I)
    (s : Projection e k) (L : Submodule ℝ (J → ℝ))
    (H : (J → ℝ) → ℝ) (b : J → ℝ) (T : (J → ℝ) →ₗ[ℝ] (J → ℝ)) (ε : ℝ) where
  spin : Spin μ H b
  intertwine : ∀ u, spin.proj (S.P.map (ev k) *ᵥ u) = S.P.map (ev k) *ᵥ s.π u
  bathSpin : ∀ q p, spin.proj ((a.frame S s).bath q p) = (a.frame S s).bath q p
  metricRange : ∀ h, a.metric h ∈ L
  bathRange : ∀ z, S.Z.map (ev k) *ᵥ z ∈ L
  momentumRange : ∀ u, S.P.map (ev k) *ᵥ u ∈ L
  reverse : ∀ x, T (T x) = x
  sign : ε = 1 ∨ ε = -1
  metric : ∀ h, T (a.metric h) = a.metric (ε • h)
  πtime : ∀ u, s.π u = u → T (S.P.map (ev k) *ᵥ u) = S.P.map (ev k) *ᵥ (-ε • u)
  auxTime : ∀ u, ∃ v, T (S.auxiliary (basis e.paired) k u) = S.auxiliary (basis e.paired) k v
  θ : (J → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ
  canonical : ∀ q p u v, θ ((a.frame S s).bath q p) ((a.frame S s).bath u v) = p ⬝ᵥ u
  signed : ∀ q p u v, let f := (a.frame S s).bath
                      (-1 : ℝ) * θ (T (f q p)) (T (f u v)) = θ (f q p) (f u v)
  A : Matrix B B ℝ
  R : Matrix B B ℝ
  N : Matrix B B ℝ
  D : Matrix B B ℝ
  blocks : ∀ q p, let f := (a.frame S s).bath
                  T (f q p) = f (A *ᵥ q + R *ᵥ p) (N *ᵥ q + D *ᵥ p)

omit [Fintype I] [DecidableEq J] in
theorem JetSymbol.injective_P (S : JetSymbol J (C × Fin 2) I) (k : Wave)
    (hk : ev k S.K.det ≠ 0) : Function.Injective (S.P.map (ev k)).mulVec := by
  rw [RingHom.map_det] at hk
  change (S.K.map (ev k)).det ≠ 0 at hk
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk))
  intro x y he
  apply hinj
  rw [K, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec, he]

variable {a : Layout J I M B}

/-- The raw span and quotient independence follow from the spatial
decomposition. The bath inclusion is faithful by the canonical pairing. -/
def Layout.Tests.raw (t : a.Tests μ S s L H b T ε)
    (hk : k ≠ 0) (full : ev k S.K.det ≠ 0) :
    Raw μ S k (basis e.paired) L (a.frame S s) H b T ε := by
  let F := a.frame S s
  obtain ⟨invol,bath⟩ := F.time_point_of_signed t.signed t.reverse t.canonical
    t.A t.R t.N t.D t.blocks
  have mom (v) : F.momentum v = S.P.map (ev k) *ᵥ s.insert v := rfl
  have aux (w) : S.auxiliary (basis e.paired) k w =
      S.P.map (ev k) *ᵥ discarded e k *ᵥ w := S.auxiliary_apply _ k w
  refine { spin := t.spin, inside := ?_, auxSpin := ?_, span := ?_,
           momentum := fun v => ⟨s.insert v,rfl⟩, independent := ?_, env := ?_,
           compatible := ?_, auxRange := ?_, A := t.A, involution := invol, sign := t.sign,
           reverse := t.reverse, auxTime := t.auxTime, metric := t.metric, πtime := ?_, bath := bath }
  · intro q p v
    have hadd (x y) : t.spin.proj (x + y) = t.spin.proj x + t.spin.proj y := by
      simp only [Spin.proj, project, map_add, smul_add]
      exact integral_add (t.spin.integrable x) (t.spin.integrable y)
    change t.spin.proj (F.bath q p + F.momentum v) = _
    rw [hadd, t.bathSpin, mom, t.intertwine, s.fixed]
  · intro u
    obtain ⟨v,hv⟩ := s.preserves u
    exact ⟨v, by rw [aux, aux, t.intertwine, hv]⟩
  · intro u
    obtain ⟨v,w,h⟩ := s.span hk u
    refine ⟨v,w,?_⟩
    rw [t.intertwine, h, mulVec_add, aux]
    rfl
  · intro v w hv
    rw [aux] at hv
    exact s.independent v w (S.injective_P k full hv)
  · intro q p
    have he : S.Z.map (ev k) *ᵥ (a.q q + a.p p) = F.bath q p := by rw [mulVec_add]; rfl
    refine ⟨_, he, fun hz => F.bath_injective t.canonical q p ?_⟩
    rw [← he, hz, mulVec_zero]
  · intro h q v p
    exact L.add_mem (L.add_mem (L.add_mem (t.metricRange h) (t.bathRange (a.q q)))
      (t.momentumRange (s.insert v))) (t.bathRange (a.p p))
  · intro u
    rw [aux]
    exact t.momentumRange _
  · intro v
    change T (F.momentum v) = F.momentum _
    rw [mom, mom, t.πtime _ (s.fixed v), map_smul]

/-- One exceptional set works for all physical momentum bases and all
dimensions of the retained space. The projectors need not be measurable
as functions of k for this pointwise conclusion. -/
theorem LocalModel.physical_reduction {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type} [Fintype W] [DecidableEq I] {L : X ≃L[ℝ] Wave} {Ω : Set Wave}
    (D : ADM (J → ℝ) V) (b : J → ℝ) (A : (C → ℝ) →ₗ[ℝ] (J → ℝ))
    (P : DerivativePart J C) (Z : Matrix (J × Fin 2) (I × Fin 2) Poly)
    (e : Coordinates C) (rot : RotationData e D b A)
    (p0 : kineticTest e D b A spinZero) (p2 : kineticTest e D b A spinTwo)
    (model : LocalModel X I C) (a : model.Analysis L Ω (ADMJets D b A P Z))
    (stable : model.P8) (hΩ : IsOpen Ω) (sep : ∀ k ∈ Ω, -k ∉ Ω)
    (μ : Measure G) [MeasurableInv G] [IsInvInvariant μ]
    (full : Matrix (J × Fin 2) (W × Fin 2) Poly) (T : Paired J →ₗ[ℝ] Paired J)
    (symm : StaticSymmetry full (ADMJets D b A P Z).H T L Ω) :
    ∀ᵐ k ∂volume.restrict Ω, ∀ {M B : Type} [Fintype M] [Fintype B]
      [DecidableEq M] [DecidableEq B] (s : Projection e k)
      (a : Layout (J × Fin 2) (I × Fin 2) M B) (d : Matrix s.Index M ℝ) (ε : ℝ),
      a.Tests μ (ADMJets D b A P Z) s (jetRange full k) (pairedEnergy D) (doubled b) T ε →
      ∃ Y : Exchange B, ((Raw.corrected (ADMJets D b A P Z) k (basis e.paired)
        (a.frame (ADMJets D b A P Z) s) (pairedEnergy D) (doubled b)).exchange Y).Connected
          (pairedEnergy D) (doubled b) T ε d := by
  let S := ADMJets D b A P Z
  filter_upwards [LocalModel.adm_reduction D b A P Z e rot p0 p2 model a stable hΩ sep μ full T symm,
    S.regular_full hΩ (full_polynomial D b A P Z (rot.full p0 p2))] with k red reg
  intro M B _ _ _ _ s layout d ε t
  have hk : k ≠ 0 := by
    intro he
    have hn := sep k reg.1
    rw [he, neg_zero] at hn
    exact hn (he ▸ reg.1)
  exact red d _ ε (t.raw hk reg.2)

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
