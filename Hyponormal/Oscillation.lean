module

public import Hyponormal.Correction
public import Hyponormal.Local
public import Hyponormal.Selection
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-!
# Comparison inside a four-dimensional ball in §5

The first estimate is at the level of quadratic forms, with the exact
squared Euclidean distance in the two moving coordinates. The inverse
order is obtained by completing the square on the real Hilbert space.
No hyponormality, compactness, or trace assumption is needed here.
-/

noncomputable section
namespace Hyponormal.Oscillation
open ContinuousLinearMap Correction
open scoped InnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable (T : H →L[ℂ] H) {a z : ℂ} {r t κ : ℝ}

def column (a : ℂ) (r : ℝ) (x : H) : WithLp 2 (H × H) :=
  (WithLp.equiv _ _).symm (adjoint (A T a) x, r • x)

lemma column_norm (a : ℂ) (r : ℝ) (x : H) :
    ‖column T a r x‖^2 = ⟪normalOp (adjoint (A T a)) r x,x⟫_ℝ := by
  rw [WithLp.prod_norm_sq_eq_of_L2, normal_pair, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  change ‖adjoint (A T a) x‖^2 + ‖r • x‖^2 = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma column_dist (a z : ℂ) (r t : ℝ) (x : H) :
    ‖column T z t x - column T a r x‖^2 = (‖z-a‖^2 + (t-r)^2) * ‖x‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖adjoint (A T z) x - adjoint (A T a) x‖^2 + ‖t • x - r • x‖^2 = _
  rw [A_adjoint_apply, A_adjoint_apply, sub_sub_sub_cancel_right, ← sub_smul,
    ← map_sub, ← sub_smul, norm_smul, norm_smul, RCLike.norm_conj, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, add_mul]

/-- Comparison before inversion, including the exact constants. -/
theorem normal_bounds (hr : 0 < r) (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hclose : ‖z-a‖^2 + (t-r)^2 ≤ (κ*r)^2) (x : H) :
    (1-κ)^2 * ⟪normalOp (adjoint (A T a)) r x,x⟫_ℝ ≤
      ⟪normalOp (adjoint (A T z)) t x,x⟫_ℝ ∧
    ⟪normalOp (adjoint (A T z)) t x,x⟫_ℝ ≤
      (1+κ)^2 * ⟪normalOp (adjoint (A T a)) r x,x⟫_ℝ := by
  have hx : r * ‖x‖ ≤ ‖column T a r x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [column_norm, normal_pair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have he : ‖column T z t x - column T a r x‖ ≤ κ * ‖column T a r x‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx hk)
    apply le_of_sq_le_sq _ (by positivity)
    rw [column_dist, ← mul_assoc, mul_pow (κ*r)]
    exact mul_le_mul_of_nonneg_right hclose (sq_nonneg _)
  have hu := abs_le.mp ((abs_norm_sub_norm_le _ _).trans he)
  rw [← column_norm, ← column_norm, ← mul_pow, ← mul_pow]
  constructor
  · apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hk1.le) (norm_nonneg _)) _ 2
    linarith only [hu.1]
  · apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    linarith only [hu.2]

section Inversion
variable (B C : H →L[ℂ] H)

lemma trial (hr : 0 < r) (ξ x : H) :
    2 * ⟪ξ,x⟫_ℝ - ⟪normalOp B r x,x⟫_ℝ ≤ ⟪resolvent B hr ξ, ξ⟫_ℝ := by
  let y := resolvent B hr ξ
  have eq : normalOp B r y = ξ := normal_resolvent B hr ξ
  have h : 0 ≤ ⟪normalOp B r (x-y),x-y⟫_ℝ := by
    rw [normal_pair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity
  rw [map_sub, inner_sub_left, inner_sub_right, normal_symm B r x y, eq,
    inner_sub_right, real_inner_comm ξ x, real_inner_comm y ξ] at h
  change _ ≤ ⟪y, ξ⟫_ℝ
  linarith only [h]

/-- An inverse comparison with no need to diagonalize the two operators. -/
theorem inverse_compare (hr : 0 < r) (ht : 0 < t) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ⟪normalOp B r x,x⟫_ℝ ≤ ⟪normalOp C t x,x⟫_ℝ)
    (ξ : H) :
    c * ⟪resolvent C ht ξ,ξ⟫_ℝ ≤ ⟪resolvent B hr ξ,ξ⟫_ℝ := by
  let y := resolvent C ht ξ
  have eq : normalOp C t y = ξ := normal_resolvent C ht ξ
  have he := h y
  rw [eq] at he
  refine le_trans ?_ (trial B hr ξ (c • y))
  rw [map_smul_of_tower, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm y ξ]
  rw [real_inner_comm y ξ] at he
  change c * ⟪y,ξ⟫_ℝ ≤ _
  linarith only [mul_le_mul_of_nonneg_left he hc.le]

end Inversion

/-- Scalar entry of the perturbation operator, allowing any ξ. -/
def j (a : ℂ) (hr : 0 < r) (ξ : H) : ℝ :=
  1 + ⟪resolvent (adjoint (A T a)) hr ξ,ξ⟫_ℝ

lemma b_j (a : ℂ) (hr : 0 < r) (ξ : H) : b (A T a) hr ξ = r^2 * j T a hr ξ := by
  rw [b, ← residual_self, residual_as_resolvent, real_inner_smul_left, j]
  ring

lemma j_pos (a : ℂ) (hr : 0 < r) (ξ : H) : 0 < j T a hr ξ := by
  have h := b_pos (A T a) hr ξ
  rw [b_j] at h
  exact pos_of_mul_pos_right h (sq_nonneg r)

theorem inverse_bounds (ξ : H) (hr : 0 < r) (ht : 0 < t) (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hclose : ‖z-a‖^2 + (t-r)^2 ≤ (κ*r)^2) :
    (1-κ)^2 * ⟪resolvent (adjoint (A T z)) ht ξ,ξ⟫_ℝ ≤
      ⟪resolvent (adjoint (A T a)) hr ξ,ξ⟫_ℝ ∧
      ⟪resolvent (adjoint (A T a)) hr ξ,ξ⟫_ℝ ≤
    (1+κ)^2 * ⟪resolvent (adjoint (A T z)) ht ξ,ξ⟫_ℝ := by
  have H₀ := normal_bounds T hr hk hk1 hclose
  constructor
  · exact inverse_compare _ _ hr ht (sq_pos_of_pos (sub_pos.mpr hk1))
      (fun x => (H₀ x).1) ξ
  · have hp : 0 < (1+κ)^2 := by positivity
    rw [← inv_mul_le_iff₀ hp]
    refine inverse_compare _ _ ht hr (inv_pos.mpr hp) (fun x => ?_) ξ
    rw [inv_mul_le_iff₀ hp]
    exact (H₀ x).2

/-- Section 5, comparison of the full J operators in quadratic form order. -/
theorem J_bounds (D : K →L[ℂ] H) (hr : 0 < r) (ht : 0 < t) (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hclose : ‖z-a‖^2 + (t-r)^2 ≤ (κ*r)^2) (e : K) :
    (1-κ)^2 * ⟪J (A T z) D ht e,e⟫_ℝ ≤ ⟪J (A T a) D hr e,e⟫_ℝ ∧
      ⟪J (A T a) D hr e,e⟫_ℝ ≤ (1+κ)^2 * ⟪J (A T z) D ht e,e⟫_ℝ := by
  have h := inverse_bounds T (D e) hr ht hk hk1 hclose
  rw [J_apply, J_apply, inner_add_left, inner_add_left, adj_inner, adj_inner,
    real_inner_self_eq_norm_sq, mul_add, mul_add]
  constructor
  · exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)) h.1
  · exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)) h.2

theorem j_bounds (ξ : H) (hr : 0 < r) (ht : 0 < t) (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hclose : ‖z-a‖^2 + (t-r)^2 ≤ (κ*r)^2) :
    (1-κ)^2 * j T z ht ξ ≤ j T a hr ξ ∧ j T a hr ξ ≤ (1+κ)^2 * j T z ht ξ := by
  have h := inverse_bounds T ξ hr ht hk hk1 hclose
  unfold j
  rw [mul_add,mul_add,mul_one,mul_one]
  exact ⟨add_le_add (by nlinarith) h.1,add_le_add (by nlinarith) h.2⟩

/-- A scalar consequence of multiplicative two-sided control. -/
lemma log_bounds {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hlo : (1-κ)^2 * u ≤ v) (hhi : v ≤ (1+κ)^2 * u) :
    |Real.log u - Real.log v| ≤ -2 * Real.log (1-κ) := by
  have hm : 0 < 1-κ := sub_pos.mpr hk1
  have hp : 0 < 1+κ := by positivity
  have l := Real.log_le_log (mul_pos (sq_pos_of_pos hm) hu) hlo
  have h := Real.log_le_log hv hhi
  rw [Real.log_mul (by positivity) hu.ne', Real.log_pow] at l h
  have aux := Real.log_nonpos (mul_pos hm hp).le
    (show (1-κ) * (1+κ) ≤ 1 by nlinarith [sq_nonneg κ])
  rw [Real.log_mul hm.ne' hp.ne'] at aux
  norm_num at l h
  rw [abs_le]
  constructor <;> linarith only [l,h,aux]

theorem log_j_bound (ξ : H) (hr : 0 < r) (ht : 0 < t) (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hclose : ‖z-a‖^2 + (t-r)^2 ≤ (κ*r)^2) :
    |Real.log (j T z ht ξ) - Real.log (j T a hr ξ)| ≤ -2 * Real.log (1-κ) := by
  have h := j_bounds T ξ hr ht hk hk1 hclose
  exact log_bounds (j_pos T z ht ξ) (j_pos T a hr ξ) hk hk1 h.1 h.2

/-- This weaker bound on U suffices for the comparison with averages. It
uses only regularized least squares and does not need harmonicity of
-log|w|² on the averaging ball. -/
theorem log_b_bound (ξ : H) (hr : 0 < r) (ht : 0 < t) (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hclose : ‖z-a‖^2 + (t-r)^2 ≤ (κ*r)^2) :
    |(-Real.log (b (A T z) ht ξ)) - (-Real.log (b (A T a) hr ξ))| ≤
      -4 * Real.log (1-κ) := by
  have h := log_j_bound T ξ hr ht hk hk1 hclose
  have hd : -(κ*r) ≤ t-r ∧ t-r ≤ κ*r := by
    have he : (t-r)^2 ≤ (κ*r)^2 := by linarith only [hclose, sq_nonneg ‖z-a‖]
    exact ⟨by linarith only [le_of_sq_le_sq (a := -(t-r)) (by rwa [neg_sq]) (mul_nonneg hk hr.le)],
      le_of_sq_le_sq he (mul_nonneg hk hr.le)⟩
  have hm : 0 < (1-κ) * r := mul_pos (sub_pos.mpr hk1) hr
  have hl : (1-κ)^2 * r^2 ≤ t^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hm.le (by linarith only [hd.1]) _
  have hu : t^2 ≤ (1+κ)^2 * r^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ht.le (by linarith only [hd.2]) _
  have hs := log_bounds (sq_pos_of_pos hr) (sq_pos_of_pos ht) hk hk1 hl hu
  rw [b_j, b_j, Real.log_mul (by positivity) (j_pos T z ht ξ).ne',
    Real.log_mul (by positivity) (j_pos T a hr ξ).ne']
  rw [abs_le] at h hs ⊢
  constructor <;> linarith only [h.1,h.2,hs.1,hs.2]


/-! ## Radius monotonicity and logarithmic bounds, Lemma 4.1 -/

theorem b_mono (ξ : H) (a : ℂ) (hr : 0 < r) (ht : 0 < t) (hrt : r ≤ t) :
    b (A T a) hr ξ ≤ b (A T a) ht ξ := by
  let B := A T a
  let u := minimizer B ht ξ
  have he : err B ht ξ ^ 2 = ‖ξ - B u‖^2 + (t * ‖u‖)^2 := by
    rw [err_sq, residual_apply]
  have h1 := minimum B hr ξ u
  have h2 := pow_le_pow_left₀ hr.le hrt 2
  have h3 := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg u))
    (mul_le_mul_of_nonneg_right hrt (norm_nonneg u)) 2
  change r^2 + err B hr ξ ^ 2 ≤ t^2 + err B ht ξ ^ 2
  linarith only [he,h1,h2,h3]

theorem U_antitone (ξ : H) (a : ℂ) (hr : 0 < r) (ht : 0 < t) (hrt : r ≤ t) :
    -Real.log (b (A T a) ht ξ) ≤ -Real.log (b (A T a) hr ξ) :=
  neg_le_neg (Real.log_le_log (b_pos _ _ _) (b_mono T ξ a hr ht hrt))

theorem j_antitone (ξ : H) (a : ℂ) (hr : 0 < r) (ht : 0 < t) (hrt : r ≤ t) :
    j T a ht ξ ≤ j T a hr ξ := by
  unfold j
  apply add_le_add le_rfl
  have h : ∀ x, 1 * ⟪normalOp (adjoint (A T a)) r x,x⟫_ℝ ≤
      ⟪normalOp (adjoint (A T a)) t x,x⟫_ℝ := by
    intro x
    rw [one_mul, normal_pair, normal_pair, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.le hrt 2) (sq_nonneg _))
  simpa only [one_mul] using inverse_compare _ _ hr ht one_pos h ξ

theorem log_estimates (ξ : H) (a : ℂ) (hr : 0 < r) (hr1 : r ≤ 1) {Λ : ℝ}
    (hentry : j T a hr ξ ≤ 1 + Λ / r^2) :
    -Real.log (1+Λ) ≤ -Real.log (b (A T a) hr ξ) ∧
      -Real.log (b (A T a) hr ξ) ≤ Real.log (1/r^2) := by
  constructor
  · apply neg_le_neg
    apply Real.log_le_log (b_pos _ _ _)
    rw [b_j]
    refine le_trans (mul_le_mul_of_nonneg_left hentry (sq_nonneg _)) ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
    exact add_le_add (pow_le_one₀ hr.le hr1) le_rfl
  · rw [one_div, Real.log_inv]
    exact neg_le_neg (Real.log_le_log (sq_pos_of_pos hr)
      (le_add_of_nonneg_right (sq_nonneg _)))

/-- A version independent of any determinant estimate. -/
theorem log_estimates_norm (ξ : H) (a : ℂ) (hr : 0 < r) (hr1 : r ≤ 1) :
    -Real.log (1+‖ξ‖^2) ≤ -Real.log (b (A T a) hr ξ) ∧
      -Real.log (b (A T a) hr ξ) ≤ Real.log (1/r^2) := by
  apply log_estimates T ξ a hr hr1
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [← b_j, mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
  exact add_le_add le_rfl (pow_le_pow_left₀ (err_nonneg _ _ _) (err_le_norm _ _ _) 2)

section Exterior
open Filter Topology Selection.Stopping

omit [CompleteSpace H] in
lemma point_eq_A (a : ℂ) : point T a = A T a := by
  ext x
  rw [A_apply]
  rfl

lemma weight_eq_b (ξ : H) (n : ℕ) (a : ℂ) :
    weight T ξ n a = b (A T a) (rad_pos n) ξ := by
  rw [weight, point_eq_A]
  rfl

lemma scaled_weight (ξ : H) (n : ℕ) (a : ℂ) :
    (4:ℝ)^n * weight T ξ n a = j T a (rad_pos n) ξ := by
  rw [weight_eq_b,b_j,← mul_assoc]
  have hs : (4:ℝ)^n * (rad n)^2 = 1 := by
    unfold rad
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    norm_num
  rw [hs,one_mul]

/-- Uniform control off the spectrum uses only one exact solution. -/
theorem j_of_solution (ξ u : H) (a : ℂ) (hr : 0 < r) (hu : A T a u = ξ) :
    j T a hr ξ ≤ 1 + ‖u‖^2 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [← b_j, mul_add, mul_one]
  have h := minimum (A T a) hr ξ u
  rw [hu, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, mul_pow] at h
  exact add_le_add le_rfl h

/-- Positive finite dyadic limit outside the spectrum, as required by
the compact selection argument of Corollary 5.2. -/
theorem outside (ξ : H) : ∀ a ∉ spectrum ℂ T, ∃ j : ℝ, 0 < j ∧
    Tendsto (fun n : ℕ => (4:ℝ)^n * weight T ξ n a) atTop (𝓝 j) := by
  intro a ha
  have hu : IsUnit (A T a) := by
    rw [spectrum.mem_iff, not_not] at ha
    exact ha
  obtain ⟨u,hu⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 ξ
  let f := fun n => j T a (rad_pos n) ξ
  have hm : Monotone f :=
    fun _ _ h => j_antitone T ξ a _ _ (rad_anti h)
  have hb : BddAbove (Set.range f) := by
    refine ⟨1 + ‖u‖^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact j_of_solution T ξ u a (rad_pos n) hu
  refine ⟨⨆ n, f n, lt_of_lt_of_le (j_pos T a (rad_pos 0) ξ) (le_ciSup hb 0), ?_⟩
  simp_rw [scaled_weight]
  exact tendsto_atTop_ciSup hm hb

end Exterior
end Hyponormal.Oscillation
