module

public import FormalizingStuff.CaldeiraLeggettGravity.Stability
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Polynomial zero sets for the localized stability argument -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Matrix

namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability

/-- A nonzero real multivariate polynomial is nonzero almost everywhere
for Lebesgue measure. Slice off one coordinate and test the leading
coefficient in the remaining variables. -/
theorem polynomial_nonzero_ae {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p ≠ 0) :
    ∀ᵐ k : Fin n → ℝ, MvPolynomial.eval k p ≠ 0 := by
  induction n with
  | zero =>
    refine Eventually.of_forall fun k hk => hp (MvPolynomial.funext fun y => ?_)
    rw [Subsingleton.elim y k, hk, map_zero]
  | succ n ih =>
    let q := MvPolynomial.finSuccEquiv ℝ n p
    have hq : q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℝ n).injective).mpr hp
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hm : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have measurable : MeasurableSet {k | MvPolynomial.eval k p ≠ 0} :=
      (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).isOpen_compl.measurableSet
    have hpair : MeasurableSet {z : ℝ × (Fin n → ℝ) | MvPolynomial.eval (e z) p ≠ 0} :=
      hm.measurable measurable
    rw [← hm.map_eq, ae_map_iff hm.measurable.aemeasurable measurable,
      Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hpair, Measure.ae_ae_comm hpair]
    filter_upwards [ih q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)] with x hx
    have neh : q.map (MvPolynomial.eval x) ≠ 0 := by
      intro he
      have h := congrArg (fun f : Polynomial ℝ => f.coeff q.natDegree) he
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h
      exact hx h
    have hfinite := (Polynomial.finite_setOfPred_isRoot neh).measure_zero (volume : Measure ℝ)
    apply ae_iff.mpr
    simp only [not_not]
    have he (t : ℝ) : e (t,x) = Fin.cons t x := Fin.insertNth_zero' t x
    simp_rw [he, MvPolynomial.eval_eq_eval_mv_eval']
    exact hfinite

abbrev Wave := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ

/-- Data for one real symmetric spatial Fourier symbol on a regular
open subset of the retained half-space. The null set may include poles
of the Schur complement. -/
structure Symbol {I : Type} [Fintype I] (domain : Set Wave)
    (E : Wave → Matrix I I ℝ) where
  regular : Set Wave
  isOpen : IsOpen regular
  subset : regular ⊆ domain
  full : ∀ᵐ k ∂(volume.restrict domain), k ∈ regular
  numerator : Matrix I I Poly
  denominator : Poly
  nonzero : ∀ k ∈ regular, MvPolynomial.eval k denominator ≠ 0
  rational : ∀ k ∈ regular, numerator.map (MvPolynomial.eval k) =
    MvPolynomial.eval k denominator • E k
  symmetric : ∀ k ∈ regular, (E k).IsHermitian
  stable : StablePackets (volume.restrict domain) regular E MvPolynomial.eval

/-- Continuity of the quadratic form follows from the rational symbol. -/
theorem Symbol.positive {I : Type} [Fintype I] [DecidableEq I]
    {domain : Set Wave} {E : Wave → Matrix I I ℝ} (s : Symbol domain E) :
    ∀ᵐ k ∂(volume.restrict domain), (E k).PosDef := by
  apply posDef_ae _ _ s.isOpen s.full E s.symmetric _ MvPolynomial.eval
    MvPolynomial.C (fun _ a => MvPolynomial.eval_C a) _ s.numerator _
    s.nonzero s.rational s.stable
  · intro k hk v
    have hc (i j : I) : ContinuousAt (fun y => E y i j) k := by
      have h := (MvPolynomial.continuous_eval (s.numerator i j)).continuousAt.div
        (MvPolynomial.continuous_eval s.denominator).continuousAt (s.nonzero k hk)
      apply h.congr_of_eventuallyEq
      filter_upwards [s.isOpen.mem_nhds hk] with y hy
      have he := congrArg (fun M : Matrix I I ℝ => M i j) (s.rational y hy)
      change MvPolynomial.eval y (s.numerator i j) =
        MvPolynomial.eval y s.denominator * E y i j at he
      exact (eq_div_iff (s.nonzero y hy)).mpr ((mul_comm _ _).trans he.symm)
    simp only [mulVec, dotProduct]
    exact tendsto_finsetSum _ fun i _ => continuousAt_const.mul
      (tendsto_finsetSum _ fun j _ => (hc i j).mul continuousAt_const)
  · intro p hp
    exact (polynomial_nonzero_ae p hp).filter_mono (ae_mono Measure.restrict_le_self)

/-- Use a single unprojected rational symbol for (99). Its two sector
restrictions may use arbitrary wavevector-dependent polarization frames.
The oscillator basis works for all data at each regular k. This is a
pointwise existence result, without a measurable selection claim. -/
theorem localized_reduction {M C B I : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype C] [Fintype B]
    [DecidableEq C] [DecidableEq B] (domain : Set Wave) (s : Wave → Sector M C B)
    (D : Matrix C M ℝ)
    (hK : ∀ᵐ k ∂(volume.restrict domain), (s k).Kᵀ = (s k).K ∧ IsUnit (s k).K.det)
    (E : Wave → Matrix I I ℝ) (symbol : Symbol domain E)
    (Q P : Wave → Matrix I B ℝ)
    (blocks : ∀ᵐ k ∂(volume.restrict domain), Function.Injective (Q k).mulVec ∧
      Function.Injective (P k).mulVec ∧
      (s k).EQ = (Q k)ᵀ * E k * Q k ∧ ((s k).reduced D).EP = (P k)ᵀ * E k * P k) :
    ∀ᵐ k ∂(volume.restrict domain),
      ∃ modes : BathModes (s k).EQ ((s k).reduced D).EP,
      ∀ h q π p, (s k).energy h q π p =
        (s k).clEnergy D modes h (π + (s k).T *ᵥ p)
        (modes.Wᵀ *ᵥ (q - (s k).S D *ᵥ h)) (modes.Uᵀ *ᵥ p) := by
  filter_upwards [hK, symbol.positive, blocks] with k hk he hb
  obtain ⟨iq, ip, eq, ep⟩ := hb
  have hq : (s k).EQ.PosDef := by
    rw [eq]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      he.conjTranspose_mul_mul_same (B := Q k) iq
  have hp : ((s k).reduced D).EP.PosDef := by
    rw [ep]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      he.conjTranspose_mul_mul_same (B := P k) ip
  obtain ⟨m⟩ := BathModes.exists_of_posDef hq hp
  exact ⟨m, (s k).energy_eq_cl D m hk.1 hk.2 hq⟩

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability
