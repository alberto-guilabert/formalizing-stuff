module

public import FormalizingStuff.CaldeiraLeggettGravity.RealPackets
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Wavevector measure and the retained half-space -/

@[expose] public noncomputable section
open scoped NNReal
open MeasureTheory
namespace FormalizingStuff.CaldeiraLeggettGravity.FourierStability.RealPacket

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (L : X ≃L[ℝ] Wave)

/-- The density of the pushforward of frequency volume in the k coordinates. -/
def jacobian : ℝ := ((volume.map L).addHaarScalarFactor volume : ℝ≥0)

theorem jacobian_pos : 0 < jacobian L :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _

theorem integral_wave (f : Wave → ℝ) :
    (∫ ξ, f (L ξ)) = jacobian L * ∫ k, f k := by
  have h : (∫ k, f k ∂volume.map L) = ∫ ξ, f (L ξ) :=
    integral_map_equiv L.toHomeomorph.toMeasurableEquiv f
  rw [← h, Measure.isAddLeftInvariant_eq_smul (volume.map L) volume,
    integral_smul_nnreal_measure]
  rfl

end

def halfSpace : Set Wave := {k | 0 < k 0}

theorem halfSpace_open : IsOpen halfSpace :=
  isOpen_lt continuous_const (continuous_apply 0)

theorem halfSpace_sep (k : Wave) (hk : k ∈ halfSpace) : -k ∉ halfSpace := by
  change 0 < k 0 at hk
  exact not_lt.mpr (neg_nonpos.mpr hk.le)

theorem halfSpace_cover : ∀ᵐ k : Wave, k ∈ halfSpace ∨ -k ∈ halfSpace := by
  let p : Wave →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hp : LinearMap.ker p ≠ ⊤ := by
    intro h
    have h1 : (fun _ => (1 : ℝ)) ∈ LinearMap.ker p := h.symm ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : ℝ) = 0 from h1)
  have he : ∀ᵐ k : Wave, k ∉ LinearMap.ker p :=
    ae_iff.mpr (by simp only [not_not]; exact Measure.addHaar_submodule volume _ hp)
  filter_upwards [he] with k hk
  change k 0 ≠ 0 at hk
  exact hk.lt_or_gt.elim (fun h => Or.inr (neg_pos.mpr h)) Or.inl

/-- The factor two is precisely the square of the amplitude normalization. -/
theorem integral_even_halfSpace (f : Wave → ℝ) (hf : Integrable f)
    (even : ∀ k, f (-k) = f k) :
    (∫ k, f k) = 2 * ∫ k in halfSpace, f k := by
  have hm := halfSpace_open.measurableSet
  have h : (∫ k in halfSpaceᶜ, f k) = ∫ k in halfSpace, f k := by
    rw [← integral_indicator hm.compl, ← integral_indicator hm,
      ← integral_neg_eq_self (halfSpace.indicator f)]
    apply integral_congr_ae
    filter_upwards [halfSpace_cover] with k hk
    rcases hk with h | h
    · simp [Set.indicator, h, halfSpace_sep k h]
    · have h' : k ∉ halfSpace := fun hk => halfSpace_sep k hk h
      simp [Set.indicator, h, h', even]
  rw [← integral_add_compl hm hf, h, two_mul]

end FormalizingStuff.CaldeiraLeggettGravity.FourierStability.RealPacket
