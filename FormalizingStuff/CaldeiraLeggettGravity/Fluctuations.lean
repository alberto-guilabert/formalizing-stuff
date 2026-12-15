module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Isotropic thermal fluctuations

Deterministic part of the finite-time comparison in the accompanying preprint.
The random forcing enters through its two-time covariance and nonnegative velocity
variance. H, G and I denote the response, its derivative and its primitive.
One can extend H oddly to use ordinary two-sided derivatives at zero.
-/

@[expose] public section
noncomputable section
open Set

namespace FormalizingStuff.CaldeiraLeggettGravity

structure Response where
  H : ℝ → ℝ
  G : ℝ → ℝ
  I : ℝ → ℝ
  H_zero : H 0 = 0
  G_zero : G 0 = 1
  I_zero : I 0 = 0
  dH : ∀ t, HasDerivAt H (G t) t
  dI : ∀ t, HasDerivAt I (H t) t
  continuous_G : Continuous G

namespace Response

variable (r : Response)

def cov (s t : ℝ) : ℝ := r.H s * r.H t - r.I s - r.I t + r.I |t - s|

/-- Evaluate the two triangles of the noise covariance integral after
substituting the response equation k * H = G - 1 (with coupling in k). -/
theorem covariance_integral {s t : ℝ} (hst : s ≤ t) :
    (∫ u in (0 : ℝ)..s, r.H (t - u) * (r.G (s - u) - 1) +
      r.H (s - u) * (r.G (t - u) - 1)) = r.cov s t := by
  let F := fun u => r.I (s - u) + r.I (t - u) - r.H (s - u) * r.H (t - u)
  have hH : Continuous r.H := continuous_iff_continuousAt.mpr fun x => (r.dH x).continuousAt
  have hG := r.continuous_G
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
  · simp [F, cov, r.I_zero, r.H_zero, abs_of_nonneg (sub_nonneg.mpr hst)]
    ring
  · intro u _
    have hi (a : ℝ) := (r.dI (a - u)).comp_const_sub a u
    have hh (a : ℝ) := (r.dH (a - u)).comp_const_sub a u
    convert ((hi s).add (hi t)).sub ((hh s).mul (hh t)) using 1
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

/-- The velocity variance is G² − 1. Its sign fixes the branch of G globally. -/
theorem velocity_ge_one (hv : ∀ t ≥ 0, 0 ≤ r.G t ^ 2 - 1)
    {t : ℝ} (ht : 0 ≤ t) : 1 ≤ r.G t := by
  have hpos : 0 < r.G t := by
    by_contra! hn
    obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' ht r.continuous_G.continuousOn
      (show (0 : ℝ) ∈ Icc (r.G t) (r.G 0) from ⟨hn, by rw [r.G_zero]; norm_num⟩)
    have h := hv u hu.1
    rw [hz] at h
    norm_num at h
  nlinarith [hv t ht]

/-- The response separates any two times by at least their elapsed time. -/
theorem clock_growth (hv : ∀ t ≥ 0, 0 ≤ r.G t ^ 2 - 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : t - s ≤ r.H t - r.H s := by
  have mono : MonotoneOn (fun x => r.H x - x) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x _ => ((r.dH x).sub (hasDerivAt_id' x)).continuousAt.continuousWithinAt
    · intro x _
      exact ((r.dH x).sub (hasDerivAt_id' x)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun y => r.H y - y) (r.G x - 1) x :=
        (r.dH x).sub (hasDerivAt_id' x)
      rw [hd.deriv]
      exact sub_nonneg.mpr (r.velocity_ge_one hv (interior_subset hx))
  linarith [show r.H s - s ≤ r.H t - t from mono hs (hs.trans hst) hst]

theorem primitive_mono (hv : ∀ t ≥ 0, 0 ≤ r.G t ^ 2 - 1) : MonotoneOn r.I (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun x _ => (r.dI x).continuousAt.continuousWithinAt
  · exact fun x _ => (r.dI x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 ≤ x := interior_subset hx
    rw [(r.dI x).deriv]
    linarith [r.clock_growth hv le_rfl hx', r.H_zero]

theorem increment_variance {s t : ℝ} (hst : s ≤ t) :
    r.cov t t + r.cov s s - 2 * r.cov s t =
      (r.H t - r.H s) ^ 2 - 2 * r.I (t - s) := by
  simp only [cov, sub_self, abs_zero, r.I_zero, abs_of_nonneg (sub_nonneg.mpr hst)]
  ring

/-- Variance of the increment after subtracting H(t)/H(T) times the endpoint. -/
def residualVariance (s t T : ℝ) : ℝ :=
  let a := (r.H t - r.H s) / r.H T
  r.cov t t + r.cov s s - 2 * r.cov s t -
    2 * a * (r.cov t T - r.cov s T) + a ^ 2 * r.cov T T

/-- Squared Gaussian increment distance is dominated by Brownian distance
in normalized response time. -/
theorem residual_variance_le (hv : ∀ t ≥ 0, 0 ≤ r.G t ^ 2 - 1)
    {s t T : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hT : 0 < T) :
    r.residualVariance s t T ≤ 4 * r.I T * ((r.H t - r.H s) / r.H T) := by
  have hm := r.primitive_mono hv
  have hI {x : ℝ} (hx : 0 ≤ x) : 0 ≤ r.I x := by
    simpa only [r.I_zero] using hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  have hHT : 0 < r.H T := by linarith [r.clock_growth hv le_rfl hT.le, r.H_zero]
  let a := (r.H t - r.H s) / r.H T
  have ha : 0 ≤ a := div_nonneg ((sub_nonneg.mpr hst).trans (r.clock_growth hv hs hst)) hHT.le
  have hb : r.I t - r.I s + r.I (T - s) - r.I (T - t) ≤ 2 * r.I T := by
    have h₁ := hm (show t ∈ Ici 0 from hs.trans hst) hT.le htT
    have h₂ := hm (show T - s ∈ Ici 0 from sub_nonneg.mpr (hst.trans htT)) hT.le
      (sub_le_self T hs)
    linarith [hI hs, hI (sub_nonneg.mpr htT)]
  calc
    _ = 2 * a * (r.I t - r.I s + r.I (T - s) - r.I (T - t)) -
        2 * r.I (t - s) - 2 * a ^ 2 * r.I T := by
      unfold residualVariance
      rw [r.increment_variance hst]
      simp only [cov, sub_self, abs_zero, r.I_zero, abs_of_nonneg (sub_nonneg.mpr htT),
        abs_of_nonneg (sub_nonneg.mpr (hst.trans htT)), a]
      field_simp
      ring
    _ ≤ 4 * r.I T * a := by
      linarith [mul_le_mul_of_nonneg_left hb ha, hI (sub_nonneg.mpr hst),
        mul_nonneg (sq_nonneg a) (hI hT.le)]

end Response

/-- Apply endpoint subtraction to both arguments of a covariance kernel. -/
def pin (H : ℝ → ℝ) (L : ℝ) (K : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  K s t - H s / H L * K L t - H t / H L * K s L +
    H s / H L * (H t / H L) * K L L

/-- At the second scale the entire leading covariance cancels, even
before taking the limit of the response. -/
theorem pin_covariance (H : ℝ → ℝ) (L : ℝ) (hL : H L ≠ 0)
    (R : ℝ → ℝ → ℝ) (δ s t : ℝ) :
    pin H L (fun u v => H u * H v + δ * R u v) s t = δ * pin H L R s t := by
  unfold pin
  field_simp
  ring

/-- Factorization after the addition formula at exponent two.
The surviving factor is the endpoint-subtracted velocity profile. -/
theorem pin_factorization (h g : ℝ → ℝ) (L : ℝ) (hL : h L ≠ 0) (β s t : ℝ) :
    pin h L (fun u v => g u * g v - h u * v - u * h v - β * h u * h v) s t =
      (g s - h s / h L * g L) * (g t - h t / h L * g L) := by
  unfold pin
  field_simp
  ring

/-- The critical finite-bath residual on the unit interval. -/
theorem cubic_residual (s t : ℝ) :
    pin (fun u => u ^ 3 / 6) 1 (fun u v => (|v - u| ^ 4 - u ^ 4 - v ^ 4) / 24) s t =
      ((s ^ 2 - s ^ 3) / 2) * ((t ^ 2 - t ^ 3) / 2) := by
  simp only [pin, Even.pow_abs (show Even 4 by decide)]
  ring

end FormalizingStuff.CaldeiraLeggettGravity
