module

public import FormalizingStuff.CaldeiraLeggettGravity.ADMCell

/-! # How a pure metric momentum transforms

The signed one-form determines the momentum part by testing against
all velocities. Testing with the arguments reversed excludes coordinate
components. This works before the bath shear of (B12) is chosen.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter Topology
namespace FormalizingStuff.CaldeiraLeggettGravity.ADMField
open FourierStability SpatialMomentum Variation

variable {B : Type} [Fintype B] {d : ℕ}

theorem detect {x y : State B} (l : lapseShift x = lapseShift y)
    (left : ∀ z, theta B x z = theta B y z)
    (right : ∀ z, theta B z x = theta B z y) : x = y := by
  apply state_ext l
  · funext i
    have h := right (gravity B (Pi.single i 1))
    rwa [theta_gravity, theta_gravity, single_one_dotProduct, single_one_dotProduct] at h
  · funext i
    have h := left (state 0 (Pi.single i 1) 0 0 0)
    change momentum x ⬝ᵥ Pi.single i 1 + impulse x ⬝ᵥ 0 =
      momentum y ⬝ᵥ Pi.single i 1 + impulse y ⬝ᵥ 0 at h
    simpa only [dotProduct_single_one, dotProduct_zero, add_zero] using h
  · classical
    funext i
    have h := right (state 0 0 0 0 (Pi.single i 1))
    change 0 ⬝ᵥ metric x + Pi.single i 1 ⬝ᵥ position x =
      0 ⬝ᵥ metric y + Pi.single i 1 ⬝ᵥ position y at h
    simpa only [single_one_dotProduct, zero_dotProduct, zero_add] using h
  · classical
    funext i
    have h := left (state 0 0 0 (Pi.single i 1) 0)
    change momentum x ⬝ᵥ 0 + impulse x ⬝ᵥ Pi.single i 1 =
      momentum y ⬝ᵥ 0 + impulse y ⬝ᵥ Pi.single i 1 at h
    simpa only [dotProduct_single_one, dotProduct_zero, zero_add] using h

variable {D : Energy B d} {a b : ℝ}

/-- Only the known metric pullback and the absence of a lapse or shift
component on a pure momentum are needed from the spacetime action. -/
theorem transform {g : State B →ₗ[ℝ] State B} {σ : ℝ} (hab : a < b)
    (symm : AffineSymmetry (homogeneous D) (theta B) g σ a b)
    (onto : Function.Surjective g) (hs : σ ≠ 0)
    (u v : Metric) (l : lapseShift (g (gravity B u)) = 0)
    (dual : ∀ x, σ * (v ⬝ᵥ metric (g x)) = u ⬝ᵥ metric x) :
    g (gravity B u) = gravity B v := by
  have law := symm.signed hab (homogeneous_smooth D).continuous
  apply detect l
  · intro z
    obtain ⟨x,rfl⟩ := onto z
    apply mul_left_cancel₀ hs
    rw [law, theta_gravity, theta_gravity, dual]
  · intro z
    obtain ⟨x,rfl⟩ := onto z
    apply mul_left_cancel₀ hs
    rw [law, gravity_theta, gravity_theta, mul_zero]

def rotateMetric (R : Tensor) (u : Metric) :=
  cartesian.read (rotate R (cartesian.write u))

theorem rotate_pairing {R : Tensor} (hr : R ∈ SO) (u v : Metric) :
    rotateMetric R u ⬝ᵥ rotateMetric R v = u ⬝ᵥ v := by
  have h := (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp hr).1
  have sx (w : Metric) : (rotate R (cartesian.write w))ᵀ = rotate R (cartesian.write w) := by
    simp [rotate, cartesian.sym, Matrix.mul_assoc]
  rw [rotateMetric, rotateMetric, ← cartesian.ortho, cartesian.left _ (sx u),
    cartesian.left _ (sx v), ← cartesian.ortho, rotate, rotate]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Rᵀ R, h, Matrix.one_mul, Matrix.trace_mul_comm R]
  simp only [Matrix.mul_assoc, h, Matrix.mul_one]

theorem rotate_gravity {g : State B →ₗ[ℝ] State B} (hab : a < b)
    (symm : AffineSymmetry (homogeneous D) (theta B) g 1 a b)
    (onto : Function.Surjective g) {R : Tensor} (hr : R ∈ SO)
    (l : ∀ x, lapseShift x = 0 → lapseShift (g x) = 0)
    (geom : ∀ x, metric (g x) = rotateMetric R (metric x)) (u : Metric) :
    g (gravity B u) = gravity B (rotateMetric R u) := by
  apply transform hab symm onto one_ne_zero u _ (l _ rfl)
  intro x
  rw [geom, rotate_pairing hr, one_mul]

theorem reverse_gravity {T : State B →ₗ[ℝ] State B} (hab : a < b)
    (symm : AffineSymmetry (homogeneous D) (theta B) T (-1) a b)
    (sq : ∀ x, T (T x) = x) (l : ∀ x, lapseShift x = 0 → lapseShift (T x) = 0)
    (geom : ∀ x, metric (T x) = metric x) (u : Metric) :
    T (gravity B u) = gravity B (-u) := by
  apply transform hab symm (fun x => ⟨T x, sq x⟩) (by norm_num) u _ (l _ rfl)
  intro x
  rw [geom, neg_dotProduct, neg_one_mul, neg_neg]

/-- Rewriting the environment by (B12) does not change the canonical
pairing. Its momentum columns are checked separately below. -/
def shear (L : Matrix B (Fin 6) ℝ) (x : State B) :=
  state (lapseShift x) (metric x) (momentum x + Lᵀ *ᵥ impulse x)
    (position x - L *ᵥ metric x) (impulse x)

theorem shear_theta (L : Matrix B (Fin 6) ℝ) (x y : State B) :
    theta B (shear L x) (shear L y) = theta B x y := by
  change (momentum x + Lᵀ *ᵥ impulse x) ⬝ᵥ metric y +
    impulse x ⬝ᵥ (position y - L *ᵥ metric y) = _
  rw [add_dotProduct, dotProduct_comm (Lᵀ *ᵥ impulse x), dotProduct_transpose_mulVec,
    dotProduct_sub, theta_apply]
  ring

theorem shear_gravity (L : Matrix B (Fin 6) ℝ) (x : State B) (u : Metric) :
    shear L (x + gravity B u) = shear L x + gravity B u := by
  have hl : lapseShift (x + gravity B u) = lapseShift x := add_zero (lapseShift x)
  have hm : metric (x + gravity B u) = metric x := add_zero (metric x)
  have hq : position (x + gravity B u) = position x := add_zero (position x)
  have hp : impulse (x + gravity B u) = impulse x := add_zero (impulse x)
  have hv : momentum (x + gravity B u) = momentum x + u := rfl
  rw [shear, hl, hm, hq, hp, hv, add_right_comm]
  funext i
  rcases i with i | i | i | i | i <;> simp [shear, gravity, state]

end FormalizingStuff.CaldeiraLeggettGravity.ADMField
