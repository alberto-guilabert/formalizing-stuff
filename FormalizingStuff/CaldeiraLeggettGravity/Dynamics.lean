module

public import FormalizingStuff.CaldeiraLeggettGravity.Langevin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # From the energy (105) to Hamilton's equations and the GLE -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory

namespace FormalizingStuff.CaldeiraLeggettGravity

variable {M C B : Type} [Fintype M] [Fintype C] [Fintype B]

omit [Fintype M] in
theorem mulVec_deriv (A : Matrix M B ℝ) (x : ℝ → B → ℝ) (v : B → ℝ) (t : ℝ)
    (hx : ∀ j, HasDerivAt (fun u => x u j) (v j) t) (i : M) :
    HasDerivAt (fun u => (A *ᵥ x u) i) ((A *ᵥ v) i) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (A := fun j u => A i j * x u j)
    (A' := fun j => A i j * v j) (fun j _ => (hx j).const_mul (A i j))

omit [Fintype B] in
private theorem line_deriv (x v : B → ℝ) (i : B) :
    HasDerivAt (fun r : ℝ => (x + r • v) i) (v i) 0 := by
  simpa only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)

private theorem quad_deriv (A : Matrix B B ℝ) (sym : Aᵀ = A) (x v : B → ℝ) :
    HasDerivAt (fun r : ℝ => ((x + r • v) ⬝ᵥ A *ᵥ (x + r • v)) / 2)
      (v ⬝ᵥ A *ᵥ x) 0 := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (line_deriv x v i).fun_mul (mulVec_deriv A (fun r => x + r • v) v 0
      (line_deriv x v) i))).div_const 2
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at h
  change HasDerivAt _ ((v ⬝ᵥ A *ᵥ x + x ⬝ᵥ A *ᵥ v) / 2) _ at h
  rw [symmetric_pairing sym x v, add_self_div_two] at h
  exact h

namespace Sector

variable [DecidableEq C] [DecidableEq B] (s : Sector M C B)
    (D : Matrix C M ℝ) (m : BathModes s.EQ (s.reduced D).EP)

/-- Oscillator force, including its metric drive. -/
def drive (h : M → ℝ) (x : B → ℝ) (j : B) : ℝ :=
  ((s.coupling D m)ᵀ *ᵥ h) j - m.ω j ^ 2 * x j

/-- Metric derivative of the displaced potential. -/
def gradient (h : M → ℝ) (x : B → ℝ) : M → ℝ :=
  s.effectiveV *ᵥ h - s.coupling D m *ᵥ
    (fun j => x j - ((s.coupling D m)ᵀ *ᵥ h) j / m.ω j ^ 2)

/-- Full first variation of (105), including the noncanonical components. -/
theorem cl_variation (hK : s.Kᵀ = s.K) (hV : s.Vᵀ = s.V) (hQ : s.EQᵀ = s.EQ)
    (h dh : M → ℝ) (π dπ : C → ℝ) (x dx p dp : B → ℝ) :
    HasDerivAt (fun r : ℝ => s.clEnergy D m (h + r • dh) (π + r • dπ)
      (x + r • dx) (p + r • dp))
      (dπ ⬝ᵥ s.K *ᵥ π + dh ⬝ᵥ s.gradient D m h x +
        (dp ⬝ᵥ p - dx ⬝ᵥ s.drive D m h x)) 0 := by
  have hsym : s.effectiveVᵀ = s.effectiveV := by
    rw [effectiveV, transpose_sub, transpose_mul, transpose_mul, transpose_transpose,
      transpose_nonsing_inv, hQ, hV, Matrix.mul_assoc]
  let c := s.coupling D m
  let a := cᵀ *ᵥ h
  let da := cᵀ *ᵥ dh
  let term := fun j (r : ℝ) => ((p + r • dp) j ^ 2 + m.ω j ^ 2 *
    ((x + r • dx) j - (cᵀ *ᵥ (h + r • dh)) j / m.ω j ^ 2) ^ 2)
  have dt (j : B) : HasDerivAt (term j)
      (2 * (dp j * p j - dx j * s.drive D m h x j -
        da j * (x j - a j / m.ω j ^ 2))) 0 := by
    have hproj := mulVec_deriv cᵀ (fun r => h + r • dh) dh 0 (line_deriv h dh) j
    have d := ((line_deriv p dp j).pow 2).fun_add
      ((((line_deriv x dx j).fun_sub (hproj.div_const (m.ω j ^ 2))).pow 2).const_mul
        (m.ω j ^ 2))
    convert d using 1
    simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, drive, da, a, c]
    have hw := (m.positive j).ne'
    field_simp
    ring
  have db := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => dt j)).div_const 2
  convert ((quad_deriv _ hK π dπ).fun_add (quad_deriv _ hsym h dh)).fun_add db using 1 <;> try rfl
  rw [gradient, dotProduct_sub]
  have hpair (u : B → ℝ) : dh ⬝ᵥ c *ᵥ u = da ⬝ᵥ u := by
    rw [dotProduct_comm da, show da = cᵀ *ᵥ dh from rfl, dotProduct_transpose_mulVec]
  change _ + (_ - dh ⬝ᵥ c *ᵥ (fun j => x j - a j / m.ω j ^ 2)) + _ = _
  rw [hpair]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, dotProduct]
  ring

/-- Hamilton's variational equation for the canonical one-form, at one time.
All four increments are independent. For a noncanonical row this imposes
stationarity, without an invented momentum or a division by its mass. -/
def HamiltonAt (h v : M → ℝ) (π dπ : C → ℝ) (x dx p dp : B → ℝ) : Prop :=
  ∀ (u : M → ℝ) (w : C → ℝ) (y z : B → ℝ),
    HasDerivAt (fun r : ℝ => s.clEnergy D m (h + r • u) (π + r • w)
      (x + r • y) (p + r • z))
      (w ⬝ᵥ D *ᵥ v - dπ ⬝ᵥ D *ᵥ u + (z ⬝ᵥ dx - y ⬝ᵥ dp)) 0

theorem hamilton_equations (hK : s.Kᵀ = s.K) (hV : s.Vᵀ = s.V) (hQ : s.EQᵀ = s.EQ)
    {h v : M → ℝ} {π dπ : C → ℝ} {x dx p dp : B → ℝ}
    (law : s.HamiltonAt D m h v π dπ x dx p dp) :
    D *ᵥ v = s.K *ᵥ π ∧ Dᵀ *ᵥ dπ = -s.gradient D m h x ∧
      dx = p ∧ dp = s.drive D m h x := by
  classical
  have H (u w y z) := (law u w y z).unique
    (s.cl_variation D m hK hV hQ h u π w x y p z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    simpa using H 0 (Pi.single i 1) 0 0
  · funext i
    have h1 := H (Pi.single i 1) 0 0 0
    rw [← dotProduct_transpose_mulVec D (Pi.single i 1) dπ] at h1
    simp at h1
    exact neg_eq_iff_eq_neg.mp h1
  · funext j
    simpa using H 0 0 0 (Pi.single j 1)
  · funext j
    simpa using H 0 0 (Pi.single j 1) 0

open Filter Topology

/-- Equation (111) for trajectories of (105). Only the derivative of
the canonical velocity is needed at t. The ambient interval T contains
the integration segment and a neighbourhood of the evaluation time. -/
theorem langevin (hK : s.Kᵀ = s.K) (hk : IsUnit s.K.det)
    (hV : s.Vᵀ = s.V) (hQ : s.EQᵀ = s.EQ)
    (t : ℝ) (T : Set ℝ) (seg : Set.uIcc 0 t ⊆ T) (ht : T ∈ 𝓝 t)
    (h v : ℝ → M → ℝ) (π dπ : ℝ → C → ℝ) (x dx p dp : ℝ → B → ℝ)
    (acc : M → ℝ)
    (law : ∀ u ∈ T, s.HamiltonAt D m (h u) (v u) (π u) (dπ u) (x u) (dx u) (p u) (dp u))
    (dh : ∀ u ∈ Set.uIcc 0 t, ∀ i, HasDerivAt (fun r => h r i) (v u i) u)
    (dv : ∀ i, HasDerivAt (fun r => (D *ᵥ v r) i) ((D *ᵥ acc) i) t)
    (dπt : ∀ i, HasDerivAt (fun r => π r i) (dπ t i) t)
    (dxt : ∀ u ∈ Set.uIcc 0 t, ∀ j, HasDerivAt (fun r => x r j) (dx u j) u)
    (dpt : ∀ u ∈ Set.uIcc 0 t, ∀ j, HasDerivAt (fun r => p r j) (dp u j) u)
    (hint : ∀ j, IntervalIntegrable
      (fun r => Real.cos (m.ω j * (t - r)) / m.ω j ^ 2 *
        ((s.coupling D m)ᵀ *ᵥ v r) j) volume 0 t) (i : M) :
    ((Dᵀ * s.K⁻¹ * D) *ᵥ acc + s.effectiveV *ᵥ h t) i +
      (∫ r in (0 : ℝ)..t, (damping (s.coupling D m) m.ω (t - r) *ᵥ v r) i) =
      initialForce (s.coupling D m) m.ω (h 0) (x 0) (p 0) t i := by
  have H (u) (hu : u ∈ T) := s.hamilton_equations D m hK hV hQ (law u hu)
  have ha : D *ᵥ acc = s.K *ᵥ dπ t := by
    funext k
    apply (dv k).unique
    apply (mulVec_deriv s.K π (dπ t) t dπt k).congr_of_eventuallyEq
    filter_upwards [ht] with u hu using congrFun (H u hu).1 k
  refine metric_gle _ _ (fun j => (m.positive j).ne') _ _ h v acc x p t dh ?_ ?_ hint ?_ i
  · intro u hu j
    rw [← (H u (seg hu)).2.2.1]
    exact dxt u hu j
  · intro u hu j
    have hdp := dpt u hu j
    rw [(H u (seg hu)).2.2.2] at hdp
    exact hdp
  · rw [← mulVec_mulVec, ha, ← mulVec_mulVec, mulVec_mulVec (dπ t),
      nonsing_inv_mul _ hk, one_mulVec, (H t (mem_of_mem_nhds ht)).2.1, gradient]
    abel

end Sector
end FormalizingStuff.CaldeiraLeggettGravity
