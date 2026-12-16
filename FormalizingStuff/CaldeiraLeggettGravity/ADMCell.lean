module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMFields

/-! # The regulated ADM action on homogeneous histories

Use the spatial divergence in (11) in volume form. On homogeneous
histories it vanishes identically, even before taking a limit. For
time reversal we change the integration variable on the given interval.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability Variation

variable {B : Type} [Fintype B] {d : ℕ}

abbrev Flux (B : Type) (d : ℕ) := Fin 3 → Jets B d → ℝ
abbrev Energy (B : Type) [Fintype B] (d : ℕ) := ADM (Jets B d) (CanonJets B d)

def divergence (F : Flux B d) (x : Wave → State B) (y : Wave) :=
  ∑ i : Fin 3, partialAt i (fun z => F i (jets d x z)) y

def hamiltonian (D : Energy B d) (F : Flux B d) (s : Set Wave) (x : Wave → State B) :=
  ∫ y in s, D.energy (jets d x y) - divergence F x y

/-- (9) and (12), with the time derivative taken on the supplied fields. -/
def action (D : Energy B d) (F : Flux B d) (s : Set Wave) (a b : ℝ)
    (x : ℝ → Wave → State B) :=
  ∫ t in a..b, (∫ y in s, theta B (x t y) (deriv (fun u => x u y) t)) -
    hamiltonian D F s (x t)

def homogeneous (D : Energy B d) (x : State B) := D.energy (constantJet d x)

variable (D : Energy B d) (F : Flux B d) (s : Set Wave) (a b : ℝ)

theorem homogeneous_smooth : ContDiff ℝ 2 (homogeneous D) :=
  D.smooth.comp (constantJet (B := B) d).contDiff

theorem divergence_constant (x : State B) (y : Wave) :
    divergence F (fun _ => x) y = 0 := by
  simp [divergence, jets_constant, partialAt]

theorem hamiltonian_constant (x : State B) :
    hamiltonian D F s (fun _ => x) = volume.real s * homogeneous D x := by
  simp only [hamiltonian, jets_constant, divergence_constant, sub_zero, setIntegral_const,
    smul_eq_mul, homogeneous]

theorem action_constant (x : ℝ → State B) :
    action D F s a b (fun t _ => x t) =
      volume.real s * ∫ t in a..b, theta B (x t) (deriv x t) - homogeneous D (x t) := by
  simp only [action, hamiltonian_constant, setIntegral_const, smul_eq_mul, ← mul_sub,
    intervalIntegral.integral_const_mul]

theorem action_affine (x v : State B) :
    action D F s a b (fun t _ => x + t • v) =
      volume.real s * ∫ t in a..b, theta B (x + t • v) v - homogeneous D (x + t • v) := by
  have hd (t : ℝ) : deriv (fun u : ℝ => x + u • v) t = v := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x).deriv
  rw [action_constant]
  simp only [hd]

theorem action_reflected (T : State B →ₗ[ℝ] State B) (x v : State B) :
    action D F s a b (fun t _ => T (x + (a + b - t) • v)) =
      volume.real s * ∫ t in a..b, (-1 : ℝ) * theta B (T (x + t • v)) (T v) -
        homogeneous D (T (x + t • v)) := by
  have hd (t : ℝ) : deriv (fun u : ℝ => T (x + (a + b - u) • v)) t = - T v := by
    have hx := ((((hasDerivAt_id' t).const_sub (a + b)).smul_const v).const_add x)
    simpa [Function.comp_def] using
      (T.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hx).deriv
  let f := fun t : ℝ => (-1 : ℝ) * theta B (T (x + t • v)) (T v) - homogeneous D (T (x + t • v))
  rw [action_constant]
  have hi := intervalIntegral.integral_comp_sub_left (a := a) (b := b) f (a + b)
  rw [add_sub_cancel_right, add_sub_cancel_left] at hi
  simp only [hd, map_neg]
  simpa only [f, neg_one_mul] using congrArg (volume.real s * ·) hi

/-- Restriction of the exact action symmetry (35) to homogeneous
histories. The two endpoint values may range over the admissible data. -/
theorem time_affine (T : State B →ₗ[ℝ] State B) (hs : volume.real s ≠ 0)
    (inv : ∀ x v, action D F s a b (fun t _ => T (x + (a + b - t) • v)) =
      action D F s a b (fun t _ => x + t • v)) :
    AffineSymmetry (homogeneous D) (theta B) T (-1) a b := by
  intro x v
  have h := inv x v
  rw [action_reflected, action_affine] at h
  exact mul_left_cancel₀ hs h

theorem rotation_affine (R : State B →ₗ[ℝ] State B) (hs : volume.real s ≠ 0)
    (inv : ∀ x v, action D F s a b (fun t _ => R (x + t • v)) =
      action D F s a b (fun t _ => x + t • v)) :
    AffineSymmetry (homogeneous D) (theta B) R 1 a b := by
  intro x v
  have h := inv x v
  simp only [map_add, map_smul, action_affine] at h
  simpa only [one_mul, map_add, map_smul] using (mul_left_cancel₀ hs h)

/-- P8 uses the second derivative of the regulated energy along the
fixed-velocity branch. For homogeneous paths the boundary term and the
volume normalization cancel before the limit. -/
theorem normalized_second (V : ℝ) (hv : 0 < V) (hs : volume.real s = V)
    (x : ℝ → State B) :
    V⁻¹ * deriv (deriv (fun r => hamiltonian D F s (fun _ => x r))) 0 =
      deriv (deriv (fun r => homogeneous D (x r))) 0 := by
  simp only [hamiltonian_constant, hs]
  let f := fun r => homogeneous D (x r)
  rw [show deriv (fun r => V * homogeneous D (x r)) = fun r => V * deriv f r from
    funext fun _ => deriv_const_mul_field V, deriv_const_mul_field, inv_mul_cancel_left₀ hv.ne']

theorem static_action (x : State B) :
    action D F s a b (fun _ _ => x) =
      volume.real s * ((b - a) * -homogeneous D x) := by
  rw [action_constant]
  simp [intervalIntegral.integral_const]

/-- A constant variation of the gravitational momentum changes no
Dirichlet configuration data. Stationarity of (9) on this family gives
the zero-velocity input to the implicit function theorem. -/
theorem rest_of_action (x : State B) (hab : a < b) (hs : volume.real s ≠ 0)
    (p6 : ∀ u, deriv (fun t : ℝ => action D F s a b
      (fun _ _ => x + t • gravity B u)) 0 = 0) :
    ∀ u, fderiv ℝ (homogeneous D) x (gravity B u) = 0 := by
  intro u
  have h := p6 u
  simp only [static_action, ← mul_assoc] at h
  let f := fun t : ℝ => x + t • gravity B u
  have hf : HasDerivAt f (gravity B u) 0 := by
    simpa [f] using (((hasDerivAt_id' (0 : ℝ)).smul_const (gravity B u)).const_add x)
  have dh := (((homogeneous_smooth D).differentiable (by norm_num)) x).hasFDerivAt
  have dt := dh.comp_hasDerivAt_of_eq 0 hf (by simp [f])
  have he := (dt.neg.const_mul (volume.real s * (b - a))).deriv
  exact neg_eq_zero.mp ((mul_eq_zero.mp (he.symm.trans h)).resolve_left
    (mul_ne_zero hs (sub_ne_zero.mpr hab.ne')))

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
