module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel

@[expose] public section


/-!
# Two-radius correction on a complex Hilbert space (Section 7)

We work with the actual regularized residual and its minimizer.  Lax–Milgram
on the underlying real Hilbert space supplies both inversions.  The energy
estimate uses positivity on the difference of two vectors, avoiding square
roots of operators.  The domain of the defect factor may be a different
Hilbert space.  There is no dimension or closed-range assumption.
-/

noncomputable section
namespace Hyponormal.Correction
open ContinuousLinearMap
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A strict lower bound on the real part of the form suffices for inversion. -/
theorem bijective_of_coercive (T : H →L[ℂ] H) {b : ℝ} (hb : 0 < b)
    (h : ∀ z, b * ‖z‖ ^ 2 ≤ ⟪T z, z⟫_ℝ) : Function.Bijective T := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp (T.restrictScalars ℝ)
  have hc : IsCoercive B := by
    refine ⟨b, hb, fun z => ?_⟩
    change b * ‖z‖ * ‖z‖ ≤ ⟪T z, z⟫_ℝ
    simpa only [sq, mul_assoc] using h z
  have he : (fun z => T z) = (fun z => hc.continuousLinearEquivOfBilin z) := by
    funext z
    apply ext_inner_right ℝ
    intro w
    rw [hc.continuousLinearEquivOfBilin_apply]
    rfl
  change Function.Bijective (fun z => T z)
  rw [he]
  exact hc.continuousLinearEquivOfBilin.bijective

lemma adj_inner (D : K →L[ℂ] H) (x : H) (y : K) :
    ⟪adjoint D x, y⟫_ℝ = ⟪x, D y⟫_ℝ := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ, adjoint_inner_left]

variable (A : H →L[ℂ] H) (D : K →L[ℂ] H) {r R t : ℝ}

/-- The regularized normal operator. -/
def normalOp (t : ℝ) : H →L[ℂ] H :=
  (adjoint A).comp A + t^2 • ContinuousLinearMap.id ℂ H

lemma normalOp_apply (t : ℝ) (x : H) :
    normalOp A t x = adjoint A (A x) + t^2 • x := rfl

lemma normal_bijective (ht : 0 < t) : Function.Bijective (normalOp A t) := by
  refine bijective_of_coercive _ (sq_pos_of_pos ht) (fun z => ?_)
  rw [normalOp_apply, inner_add_left, adj_inner, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

def normalEquiv (ht : 0 < t) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective (normalOp A t)
    (LinearMap.ker_eq_bot.mpr (normal_bijective A ht).1)
    (LinearMap.range_eq_top.mpr (normal_bijective A ht).2)

/-- The minimizer of the regularized least squares functional. -/
def minimizer (ht : 0 < t) : H →L[ℂ] H :=
  (normalEquiv A ht).symm.toContinuousLinearMap.comp (adjoint A)

/-- The residual operator F at the given radius. -/
def residual (ht : 0 < t) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H - A.comp (minimizer A ht)

lemma residual_apply (ht : 0 < t) (x : H) :
    residual A ht x = x - A (minimizer A ht x) := rfl

lemma normal_equation (ht : 0 < t) (x : H) :
    adjoint A (residual A ht x) = t^2 • minimizer A ht x := by
  have h : normalOp A t (minimizer A ht x) = adjoint A x :=
    (normalEquiv A ht).apply_symm_apply (adjoint A x)
  rw [normalOp_apply] at h
  rw [residual_apply, map_sub, ← h, add_sub_cancel_left]

/-- The equation identifying the residual with t²(AA* + t²I)⁻¹. -/
lemma residual_equation (ht : 0 < t) (x : H) :
    A (adjoint A (residual A ht x)) + t^2 • residual A ht x = t^2 • x := by
  rw [normal_equation, A.map_smul_of_tower, ← smul_add, residual_apply,
    add_sub_cancel]

def err (ht : 0 < t) (x : H) : ℝ :=
  Real.sqrt (‖residual A ht x‖^2 + (t * ‖minimizer A ht x‖)^2)

lemma err_nonneg (ht : 0 < t) (x : H) : 0 ≤ err A ht x := Real.sqrt_nonneg _

lemma err_sq (ht : 0 < t) (x : H) :
    err A ht x ^ 2 = ‖residual A ht x‖^2 + (t * ‖minimizer A ht x‖)^2 :=
  Real.sq_sqrt (by positivity)

lemma residual_pair (ht : 0 < t) (x y : H) :
    ⟪residual A ht x, y⟫_ℝ =
      ⟪residual A ht x, residual A ht y⟫_ℝ +
      t^2 * ⟪minimizer A ht x, minimizer A ht y⟫_ℝ := by
  rw [residual_apply A ht y, inner_sub_right, ← adj_inner, normal_equation,
    real_inner_smul_left, sub_add_cancel]

lemma residual_self (ht : 0 < t) (x : H) :
    ⟪residual A ht x, x⟫_ℝ = err A ht x ^ 2 := by
  rw [residual_pair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, err_sq, mul_pow]

lemma residual_le (ht : 0 < t) (x : H) : ‖residual A ht x‖ ≤ err A ht x := by
  apply le_of_sq_le_sq _ (err_nonneg A ht x)
  rw [err_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma minimizer_le (ht : 0 < t) (x : H) : t * ‖minimizer A ht x‖ ≤ err A ht x := by
  apply le_of_sq_le_sq _ (err_nonneg A ht x)
  rw [err_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma adj_residual_le (ht : 0 < t) (x : H) :
    ‖adjoint A (residual A ht x)‖ ≤ t * err A ht x := by
  rw [normal_equation, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (minimizer_le A ht x) ht.le

/-- Completing the square. In particular 'err' is the minimum from Section 3. -/
theorem minimum (ht : 0 < t) (x u : H) :
    err A ht x ^ 2 ≤ ‖x - A u‖^2 + (t * ‖u‖)^2 := by
  let v := minimizer A ht x
  have e : x - A u = residual A ht x - A (u - v) := by
    rw [residual_apply, map_sub]
    unfold v
    abel
  rw [e, norm_sub_sq_real, ← adj_inner, normal_equation, real_inner_smul_left,
    inner_sub_right, real_inner_self_eq_norm_sq, err_sq]
  have hv := mul_nonneg (sq_nonneg t) (sq_nonneg ‖v - u‖)
  rw [norm_sub_sq_real] at hv
  dsimp [v] at hv ⊢
  linarith only [hv, sq_nonneg ‖A (u - minimizer A ht x)‖]

lemma residual_cross_le (ht : 0 < t) (x y : H) :
    2 * ⟪residual A ht x, y⟫_ℝ ≤ err A ht x ^ 2 + err A ht y ^ 2 := by
  have e : ⟪residual A ht y, x⟫_ℝ = ⟪residual A ht x, y⟫_ℝ := by
    rw [residual_pair, residual_pair A ht x y, real_inner_comm (residual A ht x),
      real_inner_comm (minimizer A ht x)]
  have h := sq_nonneg (err A ht (x - y))
  rw [← residual_self, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    residual_self, residual_self, e] at h
  linarith only [h]

/-- The operator B on the defect space. -/
def defectOp (ht : 0 < t) : K →L[ℂ] K :=
  t^2 • ContinuousLinearMap.id ℂ K + (adjoint D).comp ((residual A ht).comp D)

lemma defectOp_apply (ht : 0 < t) (c : K) :
    defectOp A D ht c = t^2 • c + adjoint D (residual A ht (D c)) := rfl

lemma defect_form (ht : 0 < t) (c : K) :
    ⟪defectOp A D ht c, c⟫_ℝ = (t * ‖c‖)^2 + err A ht (D c)^2 := by
  rw [defectOp_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    adj_inner, residual_self, mul_pow]

/-- Quadratic-form statement of the order assumption 2 B_r ≤ B_R. -/
def Half (hr : 0 < r) (hR : 0 < R) : Prop :=
  ∀ c : K, 2 * ⟪defectOp A D hr c, c⟫_ℝ ≤ ⟪defectOp A D hR c, c⟫_ℝ

/-- The auxiliary equation on the defect space is always solvable. -/
theorem defect_bijective (hr : 0 < r) (hR : 0 < R) (half : Half A D hr hR) :
    Function.Bijective (defectOp A D hR - defectOp A D hr) := by
  refine bijective_of_coercive _ (show 0 < R^2 / 2 by positivity) (fun c => ?_)
  have h := half c
  rw [sub_apply, inner_sub_left]
  have hR' := defect_form A D hR c
  linarith only [h, hR', sq_nonneg (err A hR (D c))]

lemma err_add_sq (ht : 0 < t) (x y : H) :
    err A ht (x + y)^2 ≤ 2 * (err A ht x^2 + err A ht y^2) := by
  have hx := residual_cross_le A ht x y
  have hy := residual_cross_le A ht y x
  rw [← residual_self, map_add, inner_add_left, inner_add_right, inner_add_right,
    residual_self, residual_self]
  linarith only [hx, hy]

/-- The estimate behind the correction. Testing the auxiliary equation
against c and using positivity at x − Dc gives the stronger bound
⟨B_R c, c⟩ ≤ 2 d² without functional calculus on the defect space. -/
lemma auxiliary (hr : 0 < r) (hR : 0 < R) (half : Half A D hr hR) (x : H) :
    ∃ c : K, (defectOp A D hR - defectOp A D hr) c = adjoint D (residual A hr x) ∧
      R * ‖c‖ ≤ 2 * err A hr x ∧ err A hR (D c) ≤ 2 * err A hr x ∧
      err A hr (x + D c) ≤ 2 * err A hr x := by
  obtain ⟨c, hc⟩ := (defect_bijective A D hr hR half).2 (adjoint D (residual A hr x))
  refine ⟨c, hc, ?_⟩
  have he := congrArg (fun y : K => ⟪y, c⟫_ℝ) hc
  change ⟪(defectOp A D hR - defectOp A D hr) c, c⟫_ℝ =
    ⟪adjoint D (residual A hr x), c⟫_ℝ at he
  rw [sub_apply, inner_sub_left, adj_inner] at he
  have hd := residual_cross_le A hr x (D c)
  have hm := half c
  have br := defect_form A D hr c
  have bR := defect_form A D hR c
  have hbound : ⟪defectOp A D hR c, c⟫_ℝ ≤ 2 * err A hr x^2 := by
    linarith only [he, hd, hm, br, sq_nonneg (r * ‖c‖)]
  have h0 := err_nonneg A hr x
  refine ⟨le_of_sq_le_sq ?_ (by positivity), le_of_sq_le_sq ?_ (by positivity),
    le_of_sq_le_sq ?_ (by positivity)⟩
  · linarith only [hbound, bR, sq_nonneg (err A hR (D c)), sq_nonneg (err A hr x)]
  · linarith only [hbound, bR, sq_nonneg (R * ‖c‖), sq_nonneg (err A hr x)]
  · linarith only [hbound, hm, br, sq_nonneg (r * ‖c‖), err_add_sq A hr x (D c)]

lemma defect_identity (hr : 0 < r) (hR : 0 < R) {x : H} {c : K}
    (hc : (defectOp A D hR - defectOp A D hr) c = adjoint D (residual A hr x)) :
    adjoint D (residual A hr (x + D c) - residual A hR (D c)) =
      (R^2 - r^2) • c := by
  rw [map_sub, map_add, map_add, ← hc, sub_apply, defectOp_apply, defectOp_apply, sub_smul]
  abel

/-- The identity for the self-commutator is used only here. -/
lemma commutator_norm
    (hcomm : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D)) (g : H) :
    ‖A g‖^2 = ‖adjoint A g‖^2 + ‖adjoint D g‖^2 := by
  have he := congrArg (fun L : H →L[ℂ] H => ⟪L g, g⟫_ℝ) hcomm
  change ⟪adjoint A (A g), g⟫_ℝ =
    ⟪A (adjoint A g) + D (adjoint D g), g⟫_ℝ at he
  rw [adj_inner, real_inner_self_eq_norm_sq, inner_add_left, real_inner_comm g,
    real_inner_comm g (D _), ← adj_inner, ← adj_inner D,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  exact he

/-- Lemma 7.1, estimates (7.4)–(7.5). The statement uses arbitrary complex
Hilbert spaces and the exact operator identity A* A = A A* + D D*. -/
theorem correction
    (hcomm : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D))
    (hr : 0 < r) (hR : 0 < R) (hlt : r < R) (half : Half A D hr hR) (x : H) :
    ∃ g u : H, ‖g‖ ≤ 5 * err A hr x ∧ ‖adjoint D g‖ ≤ 2 * R * err A hr x ∧
      ‖A g‖ ≤ 7 * R * err A hr x ∧ x - g = A u ∧ ‖u‖ ≤ 5 * err A hr x / r := by
  obtain ⟨c, hc, hcn, hbig, hsmall⟩ := auxiliary A D hr hR half x
  let g := residual A hr (x + D c) - residual A hR (D c)
  let u := minimizer A hr (x + D c) - minimizer A hR (D c)
  have hd := err_nonneg A hr x
  have hg : ‖g‖ ≤ 5 * err A hr x := by
    refine (norm_sub_le _ _).trans ?_
    linarith only [residual_le A hr (x + D c), residual_le A hR (D c), hsmall, hbig, hd]
  have hD : ‖adjoint D g‖ ≤ 2 * R * err A hr x := by
    dsimp [g]
    rw [defect_identity A D hr hR hc, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith) hlt.le))]
    linarith only [mul_le_mul_of_nonneg_left hcn hR.le,
      mul_nonneg (sq_nonneg r) (norm_nonneg c)]
  have hadj : ‖adjoint A g‖ ≤ 5 * R * err A hr x := by
    dsimp [g]
    rw [map_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith only [adj_residual_le A hr (x + D c), adj_residual_le A hR (D c),
      mul_le_mul_of_nonneg_left hsmall hr.le, mul_le_mul_of_nonneg_left hbig hR.le,
      mul_le_mul_of_nonneg_right hlt.le hd, mul_nonneg hR.le hd]
  refine ⟨g, u, hg, hD, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [commutator_norm A D hcomm]
    linarith only [sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 5 * R * err A hr x by positivity) |>.mpr hadj,
      sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 2 * R * err A hr x by positivity) |>.mpr hD,
      sq_nonneg (R * err A hr x)]
  · dsimp [g, u]
    rw [residual_apply, residual_apply, map_sub]
    abel
  · rw [le_div_iff₀ hr, mul_comm]
    dsimp [u]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr.le).trans ?_
    linarith only [minimizer_le A hr (x + D c), minimizer_le A hR (D c), hsmall, hbig, hd,
      mul_le_mul_of_nonneg_right hlt.le (norm_nonneg (minimizer A hR (D c)))]

/-- Here A = a I − T, so 'shift A z' is the operator at the centre a + z. -/
def shift (z : ℂ) : H →L[ℂ] H := A + z • ContinuousLinearMap.id ℂ H

omit [CompleteSpace H] in
lemma shift_apply (z : ℂ) (x : H) : shift A z x = A x + z • x := rfl

lemma trial (ht : 0 < t) (x u : H) : err A ht x ≤ ‖x - A u‖ + t * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [minimum A ht x u, mul_nonneg (norm_nonneg (x - A u))
    (mul_nonneg ht.le (norm_nonneg u))]

lemma err_le_norm (ht : 0 < t) (x : H) : err A ht x ≤ ‖x‖ := by
  simpa using trial A ht x 0

/-- Equation (7.1). -/
theorem test (z : ℂ) (ht : 0 < t) (u : H) :
    err (shift A z) ht (A u) ≤ (‖z‖ + t) * ‖u‖ := by
  have h := trial (shift A z) ht (A u) u
  rw [shift_apply, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul] at h
  rwa [add_mul]

/-- Equation (7.2), including the sharp coefficient of the centre change. -/
theorem move (z : ℂ) (ht : 0 < t) (x : H) :
    err (shift A z) ht x ≤ (1 + ‖z‖ / t) * err A ht x := by
  let u := minimizer A ht x
  have he : x - shift A z u = residual A ht x - z • u := by
    rw [shift_apply, sub_add_eq_sub_sub, residual_apply]
  have hsub := norm_sub_le (residual A ht x) (z • u)
  rw [norm_smul] at hsub
  have hi := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hsub
  have hh := minimum (shift A z) ht x u
  rw [he] at hh
  have hd := err_nonneg A ht x
  calc
    err (shift A z) ht x ≤ err A ht x + ‖z‖ * ‖u‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      have hm := mul_le_mul_of_nonneg_right (residual_le A ht x)
        (mul_nonneg (norm_nonneg z) (norm_nonneg u))
      have hv : err A ht x ^ 2 = ‖residual A ht x‖^2 + (t * ‖u‖)^2 := err_sq A ht x
      linarith only [hi, hh, hm, hv]
    _ ≤ err A ht x + ‖z‖ * (err A ht x / t) := by
      have hx : ‖u‖ ≤ err A ht x / t := (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact minimizer_le A ht x)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (norm_nonneg z))
    _ = (1 + ‖z‖ / t) * err A ht x := by ring

/-- Equation (7.3) for b_t = t² + d_t(ξ)². -/
theorem move_b (z : ℂ) (ht : 0 < t) (ξ : H) :
    t^2 + err (shift A z) ht ξ ^ 2 ≤
      (1 + ‖z‖ / t)^2 * (t^2 + err A ht ξ ^ 2) := by
  have hd := err_nonneg A ht ξ
  have hx := (sq_le_sq₀ (err_nonneg (shift A z) ht ξ) (by positivity)).mpr (move A z ht ξ)
  have h1 : 1 ≤ 1 + ‖z‖ / t := le_add_of_nonneg_right (by positivity)
  have hy := mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (by norm_num) (by positivity)).mpr h1) (sq_nonneg t)
  linarith only [hx, hy]

/-- Equation (7.6). The trial vector z⁻¹ g gives the estimate directly. -/
theorem far {g : H} {d : ℝ} (hd : 0 ≤ d) (hg : ‖g‖ ≤ 5 * d)
    (ha : ‖A g‖ ≤ 7 * R * d) {z : ℂ} (hz : z ≠ 0) (ht : 0 < t) :
    err (shift A z) ht g ≤ 7 * (R + t) / ‖z‖ * d := by
  have h := trial (shift A z) ht g (z⁻¹ • g)
  have e : g - shift A z (z⁻¹ • g) = -(z⁻¹ • A g) := by
    rw [shift_apply, map_smul, smul_inv_smul₀ hz]
    abel
  rw [e, norm_neg, norm_smul, norm_smul, norm_inv] at h
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_left ha (inv_nonneg.mpr (norm_nonneg z))
  have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ t * ‖z‖⁻¹ by positivity)
  rw [div_eq_mul_inv]
  linarith only [h1, h2, show 0 ≤ t * ‖z‖⁻¹ * d by positivity]

/-- Lemma 7.1 with one choice of g and u working for every other centre
and every positive test radius. -/
theorem correction_with_far
    (hcomm : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D))
    (hr : 0 < r) (hR : 0 < R) (hlt : r < R) (half : Half A D hr hR) (x : H) :
    ∃ g u : H, ‖g‖ ≤ 5 * err A hr x ∧ ‖adjoint D g‖ ≤ 2 * R * err A hr x ∧
      ‖A g‖ ≤ 7 * R * err A hr x ∧ x - g = A u ∧ ‖u‖ ≤ 5 * err A hr x / r ∧
      ∀ (z : ℂ), z ≠ 0 → ∀ (t : ℝ) (ht : 0 < t),
        err (shift A z) ht g ≤ 7 * (R + t) / ‖z‖ * err A hr x := by
  obtain ⟨g, u, hg, hD, ha, he, hu⟩ := correction A D hcomm hr hR hlt half x
  exact ⟨g, u, hg, hD, ha, he, hu, fun _ hz _ ht =>
    far A (err_nonneg A hr x) hg ha hz ht⟩

/-! ### The adjoint equation -/

/-- (A* A + t² I)⁻¹ on the whole Hilbert space. -/
def resolvent (ht : 0 < t) : H →L[ℂ] H := (normalEquiv A ht).symm.toContinuousLinearMap

lemma normal_resolvent (ht : 0 < t) (x : H) :
    normalOp A t (resolvent A ht x) = x := (normalEquiv A ht).apply_symm_apply x

lemma resolvent_normal (ht : 0 < t) (x : H) :
    resolvent A ht (normalOp A t x) = x := (normalEquiv A ht).symm_apply_apply x

lemma normal_pair (t : ℝ) (x y : H) :
    ⟪normalOp A t x, y⟫_ℝ = ⟪A x, A y⟫_ℝ + t^2 * ⟪x, y⟫_ℝ := by
  rw [normalOp_apply, inner_add_left, adj_inner, real_inner_smul_left]

lemma normal_symm (t : ℝ) (x y : H) :
    ⟪normalOp A t x, y⟫_ℝ = ⟪x, normalOp A t y⟫_ℝ := by
  rw [normal_pair, real_inner_comm (normalOp A t y), normal_pair, real_inner_comm (A x),
    real_inner_comm x]

lemma resolvent_symm (ht : 0 < t) (x y : H) :
    ⟪resolvent A ht x, y⟫_ℝ = ⟪x, resolvent A ht y⟫_ℝ := by
  have h := normal_symm A t (resolvent A ht x) (resolvent A ht y)
  rw [normal_resolvent, normal_resolvent] at h
  exact h.symm

lemma residual_as_resolvent (ht : 0 < t) (x : H) :
    residual A ht x = t^2 • resolvent (adjoint A) ht x := by
  apply (normal_bijective (adjoint A) ht).1
  rw [map_smul_of_tower, normal_resolvent, normalOp_apply, adjoint_adjoint]
  exact residual_equation A ht x

def J (ht : 0 < t) : K →L[ℂ] K :=
  ContinuousLinearMap.id ℂ K + (adjoint D).comp ((resolvent (adjoint A) ht).comp D)

lemma J_apply (ht : 0 < t) (h : K) :
    J A D ht h = h + adjoint D (resolvent (adjoint A) ht (D h)) := rfl

lemma defect_is_scaled_J (ht : 0 < t) (c : K) :
    defectOp A D ht c = t^2 • J A D ht c := by
  rw [defectOp_apply, residual_as_resolvent, map_smul_of_tower, J_apply, smul_add]

def Y (ht : 0 < t) (h : K) : H := resolvent A ht (D h)

def invJ (ht : 0 < t) : K →L[ℂ] K :=
  ContinuousLinearMap.id ℂ K - (adjoint D).comp ((resolvent A ht).comp D)

lemma invJ_apply (ht : 0 < t) (h : K) :
    invJ A D ht h = h - adjoint D (Y A D ht h) := rfl

variable (comm : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D))
include comm

lemma normal_difference (t : ℝ) (x : H) :
    normalOp A t x = normalOp (adjoint A) t x + D (adjoint D x) := by
  have eq : adjoint A (A x) = A (adjoint A x) + D (adjoint D x) :=
    congrArg (fun L : H →L[ℂ] H => L x) comm
  rw [normalOp_apply, normalOp_apply, adjoint_adjoint, eq]
  abel

lemma adjoint_equation (ht : 0 < t) (h : K) :
    normalOp (adjoint A) t (Y A D ht h) = D (invJ A D ht h) := by
  have e := normal_resolvent A ht (D h)
  change normalOp A t (Y A D ht h) = D h at e
  rw [normal_difference A D comm] at e
  rw [invJ_apply, map_sub, ← e, add_sub_cancel_right]

lemma Y_alt (ht : 0 < t) (h : K) :
    Y A D ht h = resolvent (adjoint A) ht (D (invJ A D ht h)) := by
  rw [← adjoint_equation A D comm, resolvent_normal]

lemma J_invJ (ht : 0 < t) (h : K) : J A D ht (invJ A D ht h) = h := by
  rw [J_apply, ← Y_alt A D comm, invJ_apply, sub_add_cancel]

lemma invJ_J (ht : 0 < t) (h : K) : invJ A D ht (J A D ht h) = h := by
  have eq : Y A D ht (J A D ht h) = resolvent (adjoint A) ht (D h) := by
    apply (normal_bijective A ht).1
    unfold Y
    rw [normal_resolvent, normal_difference A D comm, normal_resolvent, J_apply, map_add]
  rw [invJ_apply, eq, J_apply, add_sub_cancel_right]

/-- Exact energy balance for the approximate solution. This includes the error
in the defect variable and implies both uniform estimates in (7.9). -/
theorem adjoint_energy (ht : 0 < t) (h : K) :
    ‖adjoint A (Y A D ht h)‖^2 + (t * ‖Y A D ht h‖)^2 +
      ‖adjoint D (Y A D ht h) - h‖^2 = ⟪invJ A D ht h, h⟫_ℝ := by
  let y := Y A D ht h
  have he := congrArg (fun x : H => ⟪x, y⟫_ℝ) (adjoint_equation A D comm ht h)
  change ⟪normalOp (adjoint A) t y, y⟫_ℝ = ⟪D (invJ A D ht h), y⟫_ℝ at he
  have hm : adjoint D y = h - invJ A D ht h := by
    rw [invJ_apply, sub_sub_cancel]
  rw [normal_pair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm y (D _), ← adj_inner, hm, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm (invJ A D ht h) h] at he
  change ‖adjoint A y‖ ^ 2 + (t * ‖y‖) ^ 2 +
    ‖adjoint D y - h‖ ^ 2 = ⟪invJ A D ht h, h⟫_ℝ
  rw [hm, sub_right_comm, sub_self, zero_sub, norm_neg, mul_pow]
  linarith only [he]

theorem energy_bounds (ht : 0 < t) (h : K) {M : ℝ}
    (dual : ⟪invJ A D ht h, h⟫_ℝ ≤ M) :
    ‖adjoint A (Y A D ht h)‖ ≤ Real.sqrt M ∧
    t * ‖Y A D ht h‖ ≤ Real.sqrt M ∧
    ‖adjoint D (Y A D ht h) - h‖ ≤ Real.sqrt M := by
  rw [← adjoint_energy A D comm ht h] at dual
  have h1 := sq_nonneg ‖adjoint A (Y A D ht h)‖
  have h2 := sq_nonneg (t * ‖Y A D ht h‖)
  have h3 := sq_nonneg ‖adjoint D (Y A D ht h) - h‖
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_, Real.le_sqrt_of_sq_le ?_⟩ <;>
    linarith only [dual, h1, h2, h3]

omit comm

/-! ### Dyadic Bochner averages

We use the restriction of dm to E ∩ Q divided by m(Q), so its total mass
is at most one. The Gaussian resolvent bound from Section 3 then reads
∫ (ℓ t ‖(X_a + t²)⁻¹w‖)² ≤ π ≤ 4 for ‖w‖ = 1. This is the only input on
the distribution of the operators at the different centres.
-/
open MeasureTheory Filter
open scoped Topology

lemma resolvent_step (hr : 0 < r) (ht : 0 < t) (x : H) :
    resolvent A ht x - resolvent A hr x =
      (r^2 - t^2) • resolvent A ht (resolvent A hr x) := by
  apply (normal_bijective A ht).1
  rw [map_sub, normal_resolvent, map_smul_of_tower, normal_resolvent]
  have h := normal_resolvent A hr x
  rw [normalOp_apply] at h
  rw [normalOp_apply, sub_smul]
  apply sub_eq_of_eq_add
  exact h.symm.trans (by abel)

omit [CompleteSpace H] in
lemma bounded_by_unit (v : H) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ w : H, ‖w‖ = 1 → ⟪w, v⟫_ℝ ≤ B) : ‖v‖ ≤ B := by
  by_cases hv : v = 0
  · simpa [hv] using hb
  have hp := norm_pos_iff.mpr hv
  have hw : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have he := h _ hw
  rwa [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, inv_mul_cancel_left₀ hp.ne'] at he

def radius (ℓ : ℝ) (n : ℕ) : ℝ := ℓ * (1/2 : ℝ)^n

lemma radius_pos {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ) : 0 < radius ℓ n := by
  unfold radius
  positivity

lemma radius_next (ℓ : ℝ) (n : ℕ) : radius ℓ (n+1) = radius ℓ n / 2 := by
  unfold radius
  rw [pow_succ]
  ring

lemma radius_scale (ℓ : ℝ) (n : ℕ) :
    radius ℓ n * (3/2 : ℝ)^n = ℓ * (3/4 : ℝ)^n := by
  rw [radius, mul_assoc, ← mul_pow]
  norm_num

variable {ℓ M : ℝ}

/-- Pointwise form of the resolvent-difference argument paired with a test vector.
We use Young's inequality instead of integral Cauchy–Schwarz. -/
lemma step_pair (hℓ : 0 < ℓ) (hM : 0 ≤ M) (n : ℕ) (x w : H) {f : ℂ} (hf : ‖f‖ ≤ 1)
    (hx : ‖resolvent A (radius_pos hℓ n) x‖ ≤ M * (3/2 : ℝ)^n) :
    ⟪w, f • resolvent A (radius_pos hℓ (n+1)) x -
      f • resolvent A (radius_pos hℓ n) x⟫_ℝ ≤
      M * (3/4 : ℝ)^n *
        ((ℓ * radius ℓ (n+1) * ‖resolvent A (radius_pos hℓ (n+1)) w‖)^2 + 1) := by
  let r := radius ℓ n
  let t := radius ℓ (n+1)
  have hr : 0 < r := radius_pos hℓ n
  have ht : 0 < t := radius_pos hℓ (n+1)
  have hrt : t = r / 2 := radius_next _ _
  have he : r^2 - t^2 = 3/2 * r * t := by rw [hrt]; ring
  have h0 : 0 ≤ r^2 - t^2 := by rw [he]; positivity
  let v := resolvent A hr x
  let W := resolvent A ht w
  have hv : ‖f • v‖ ≤ M * (3/2 : ℝ)^n := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hf).trans hx
  rw [← smul_sub, resolvent_step, smul_comm f, real_inner_smul_right,
    ← map_smul, ← resolvent_symm]
  change (r^2 - t^2) * ⟪W, f • v⟫_ℝ ≤ M * (3/4 : ℝ)^n * ((ℓ * t * ‖W‖)^2 + 1)
  calc
    _ ≤ (r^2 - t^2) * (‖W‖ * (M * (3/2 : ℝ)^n)) :=
      mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) h0
    _ = M * (3/4 : ℝ)^n * (3/2 * (ℓ * t * ‖W‖)) := by
      rw [he]
      have hscale : r * (3/2 : ℝ)^n = ℓ * (3/4 : ℝ)^n := radius_scale _ _
      linarith only [congrArg (fun a : ℝ => M * t * ‖W‖ * a) hscale]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [sq_nonneg (ℓ * t * ‖W‖ - 3/4)]

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]

/-- Normalized version of the second Gaussian estimate, restricted to the given set. -/
def Gaussian (μ : Measure ι) (P : ι → H →L[ℂ] H) (hℓ : 0 < ℓ) : Prop :=
  ∀ (n : ℕ) (w : H), ‖w‖ = 1 →
    let G := fun a => (ℓ * radius ℓ n * ‖resolvent (P a) (radius_pos hℓ n) w‖)^2
    Integrable G μ ∧ (∫ a, G a ∂μ) ≤ 4

def field (P : ι → H →L[ℂ] H) (q : ι → H) (hℓ : 0 < ℓ) (n : ℕ) (a : ι) : H :=
  resolvent (P a) (radius_pos hℓ n) (q a)

def weighted (μ : Measure ι) (P : ι → H →L[ℂ] H) (q : ι → H) (hℓ : 0 < ℓ)
    (f : ι → ℂ) (n : ℕ) : H :=
  ∫ a, f a • field P q hℓ n a ∂μ

variable {P : ι → H →L[ℂ] H} {q : ι → H} {f : ι → ℂ}

omit [CompleteSpace H] in
lemma bounded_smul {x : H} {z : ℂ} (hz : ‖z‖ ≤ 1) (hx : ‖x‖ ≤ M) :
    ‖z • x‖ ≤ M := by
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hx

lemma weighted_integrable {hℓ : 0 < ℓ}
    (meas : ∀ n, AEStronglyMeasurable (field P q hℓ n) μ)
    (bound : ∀ n a, ‖field P q hℓ n a‖ ≤ M * (3/2 : ℝ)^n)
    (mf : AEStronglyMeasurable f μ) (bf : ∀ a, ‖f a‖ ≤ 1) (n : ℕ) :
    Integrable (fun a => f a • field P q hℓ n a) μ := by
  exact (integrable_const _).mono' (mf.smul (meas n))
    (ae_of_all _ (fun a => bounded_smul (bf a) (bound n a)))

lemma weighted_step {hℓ : 0 < ℓ} (hM : 0 ≤ M) (mass : μ.real Set.univ ≤ 1)
    (gauss : Gaussian μ P hℓ)
    (meas : ∀ n, AEStronglyMeasurable (field P q hℓ n) μ)
    (bound : ∀ n a, ‖field P q hℓ n a‖ ≤ M * (3/2 : ℝ)^n)
    (mf : AEStronglyMeasurable f μ) (bf : ∀ a, ‖f a‖ ≤ 1) (n : ℕ) :
    dist (weighted μ P q hℓ f n) (weighted μ P q hℓ f (n+1)) ≤
      (5 * M) * (3/4 : ℝ)^n := by
  have hi := weighted_integrable meas bound mf bf
  rw [dist_comm, dist_eq_norm, weighted, weighted, ← integral_sub (hi (n+1)) (hi n)]
  apply bounded_by_unit _ (by positivity)
  intro w hw
  let G := fun a => (ℓ * radius ℓ (n+1) * ‖resolvent (P a) (radius_pos hℓ (n+1)) w‖)^2
  have hg : Integrable G μ ∧ (∫ a, G a ∂μ) ≤ 4 := gauss (n+1) w hw
  let V := fun a => f a • field P q hℓ (n+1) a - f a • field P q hℓ n a
  have hv : Integrable V μ := (hi (n+1)).sub (hi n)
  let L : H →L[ℝ] ℝ := innerSL ℝ w
  change L (∫ a, V a ∂μ) ≤ _
  rw [← L.integral_comp_comm hv]
  have hi' : Integrable (fun a => G a + 1) μ := hg.1.add (integrable_const _)
  calc
    _ ≤ ∫ a, (M * (3/4 : ℝ)^n) * (G a + 1) ∂μ := by
      exact integral_mono (L.integrable_comp hv) (hi'.const_mul _)
        (fun a => step_pair (P a) hℓ hM n (q a) w (bf a) (bound n a))
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hg.1 (integrable_const _), integral_const,
        smul_eq_mul, mul_one]
      have hi'' := mul_le_mul_of_nonneg_left (add_le_add hg.2 mass)
        (show 0 ≤ M * (3/4 : ℝ)^n by positivity)
      linarith only [hi'']

/-- Norm convergence of all bounded measurable weighted averages in (7.10).
The constant 21 multiplies the initial bound M. -/
theorem weighted_limit {hℓ : 0 < ℓ} (hM : 0 ≤ M) (mass : μ.real Set.univ ≤ 1)
    (gauss : Gaussian μ P hℓ)
    (meas : ∀ n, AEStronglyMeasurable (field P q hℓ n) μ)
    (bound : ∀ n a, ‖field P q hℓ n a‖ ≤ M * (3/2 : ℝ)^n)
    (mf : AEStronglyMeasurable f μ) (bf : ∀ a, ‖f a‖ ≤ 1) :
    ∃ Z : H, Tendsto (weighted μ P q hℓ f) atTop (𝓝 Z) ∧ ‖Z‖ ≤ 21 * M := by
  have hs := weighted_step hM mass gauss meas bound mf bf
  have hr : (3/4 : ℝ) < 1 := by norm_num
  obtain ⟨Z, hZ⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ hr hs)
  have hfirst : ‖weighted μ P q hℓ f 0‖ ≤ M := by
    refine (norm_integral_le_of_norm_le_const (μ := μ) (C := M) ?_).trans
      (mul_le_of_le_one_right hM mass)
    exact ae_of_all _ fun a => bounded_smul (bf a) (by simpa using bound 0 a)
  have hd := dist_le_of_le_geometric_of_tendsto₀ _ _ hr hs hZ
  refine ⟨Z, hZ, ?_⟩
  have h := dist_triangle (0 : H) (weighted μ P q hℓ f 0) Z
  rw [dist_zero_left, dist_zero_left] at h
  norm_num at hd
  linarith only [h, hd, hfirst]

/-- The quantity b_t evaluated on ξ. -/
def b (ht : 0 < t) (ξ : H) := t^2 + err A ht ξ ^ 2

lemma b_pos (ht : 0 < t) (ξ : H) : 0 < b A ht ξ := by unfold b; positivity

lemma b_eq (ht : 0 < t) (e : K) (he : ‖e‖ = 1) :
    b A ht (D e) = t^2 * ⟪J A D ht e, e⟫_ℝ := by
  have h := defect_form A D ht e
  rw [defect_is_scaled_J, real_inner_smul_left, he, mul_one] at h
  exact h.symm

variable {m : ℝ}

lemma b_lower (hℓ : 0 < ℓ) (ξ : H) (initial : m ≤ b A hℓ ξ)
    (slow : ∀ n : ℕ, b A (radius_pos hℓ n) ξ * (4/9 : ℝ) ≤
      b A (radius_pos hℓ (n+1)) ξ) (n : ℕ) :
    m * (4/9 : ℝ)^n ≤ b A (radius_pos hℓ n) ξ := by
  induction n with
  | zero =>
    simpa [b, radius] using initial
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (by norm_num)).trans (slow n)

/-- Convert the inverse estimate of Section 6 to a geometric energy bound.
A per-step lower factor 4/9 for b suffices. -/
lemma geometric_dual (hℓ : 0 < ℓ) (hm : 0 < m) (e h : K) (he : ‖e‖ = 1)
    (initial : m ≤ b A hℓ (D e))
    (slow : ∀ n : ℕ, b A (radius_pos hℓ n) (D e) * (4/9 : ℝ) ≤
      b A (radius_pos hℓ (n+1)) (D e))
    (dual : ∀ n : ℕ, ⟪invJ A D (radius_pos hℓ n) h, h⟫_ℝ ≤
      32 / ⟪J A D (radius_pos hℓ n) e, e⟫_ℝ) (n : ℕ) :
    ⟪invJ A D (radius_pos hℓ n) h, h⟫_ℝ ≤
      (ℓ * Real.sqrt (32 / m) * (3/4 : ℝ)^n)^2 := by
  have hr := radius_pos hℓ n
  have hb := b_pos A hr (D e)
  have eq := b_eq A D hr e he
  have hj : 0 < ⟪J A D hr e, e⟫_ℝ :=
    pos_of_mul_pos_right (eq ▸ hb) (sq_nonneg _)
  refine (dual n).trans ((div_le_iff₀ hj).mpr ?_)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  calc
    (radius ℓ n)^2 * 32 =
        (ℓ * Real.sqrt (32 / m) * (3/4 : ℝ)^n)^2 * (m * (4/9 : ℝ)^n) := by
      rw [radius, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hs : ((3/4 : ℝ)^n)^2 * (4/9 : ℝ)^n = ((1/2 : ℝ)^n)^2 := by
        rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow, ← pow_mul, mul_comm n, pow_mul]
        norm_num
      rw [← hs]
      have hm' : (32 / m) * m = 32 := div_mul_cancel₀ _ hm.ne'
      linarith only [congrArg (fun z : ℝ => ℓ^2 * ((3/4 : ℝ)^n)^2 * (4/9 : ℝ)^n * z) hm']
    _ ≤ (ℓ * Real.sqrt (32 / m) * (3/4 : ℝ)^n)^2 * b A hr (D e) :=
      mul_le_mul_of_nonneg_left (b_lower A hℓ (D e) initial slow n) (sq_nonneg _)
    _ = _ := by rw [eq]; ring

lemma field_bounds (hℓ : 0 < ℓ) (hM : 0 ≤ M) (h : K)
    (hcomm : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D))
    (dual : ∀ n : ℕ, ⟪invJ A D (radius_pos hℓ n) h, h⟫_ℝ ≤
      (ℓ * M * (3/4 : ℝ)^n)^2) (n : ℕ) :
    ‖Y A D (radius_pos hℓ n) h‖ ≤ M * (3/2 : ℝ)^n ∧
    ‖adjoint A (Y A D (radius_pos hℓ n) h)‖ ≤ ℓ * M * (3/4 : ℝ)^n ∧
    ‖adjoint D (Y A D (radius_pos hℓ n) h) - h‖ ≤ ℓ * M * (3/4 : ℝ)^n := by
  have hE := energy_bounds A D hcomm (radius_pos hℓ n) h (dual n)
  rw [Real.sqrt_sq (by positivity)] at hE
  refine ⟨le_of_mul_le_mul_left ?_ (radius_pos hℓ n), hE.1, hE.2.2⟩
  refine hE.2.1.trans_eq ?_
  rw [mul_left_comm (radius ℓ n) M, radius_scale]
  ring

/-- Passage to a limit under a bounded linear map when the error vanishes
uniformly at a geometric rate. The vector fields need not converge pointwise. -/
theorem compare_integrals (L : H →L[ℂ] K) {u : ℕ → ι → H} {v : ℕ → ι → K}
    {Z : H} {W : K} {C : ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hv : ∀ n, Integrable (v n) μ)
    (hZ : Tendsto (fun n => ∫ a, u n a ∂μ) atTop (𝓝 Z))
    (hW : Tendsto (fun n => ∫ a, v n a ∂μ) atTop (𝓝 W))
    (bound : ∀ n a, ‖L (u n a) - v n a‖ ≤ C * (3/4 : ℝ)^n) :
    L Z = W := by
  let E := fun n => L (∫ a, u n a ∂μ) - ∫ a, v n a ∂μ
  have he : Tendsto E atTop (𝓝 (L Z - W)) := ((L.continuous.tendsto _).comp hZ).sub hW
  have hz : Tendsto (fun n => C * (3/4 : ℝ)^n * μ.real Set.univ) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3/4 by norm_num) (by norm_num)).const_mul C).mul_const (μ.real Set.univ)
  have he0 : Tendsto E atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun n => norm_nonneg _) (fun n => ?_)
    dsimp [E]
    rw [← L.integral_comp_comm (hu n), ← integral_sub (L.integrable_comp (hu n)) (hv n)]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ (bound n))
  exact sub_eq_zero.mp (tendsto_nhds_unique he he0)

/-- The pairing and adjoint estimates in (7.11).  The displacement
c is the conjugate of the difference of the two centres. -/
theorem mean_properties {hℓ : 0 < ℓ} (hM : 0 ≤ M) (mass : μ.real Set.univ ≤ 1)
    (gauss : Gaussian μ P hℓ) (meas : ∀ n, AEStronglyMeasurable (field P q hℓ n) μ)
    (bound : ∀ n a, ‖field P q hℓ n a‖ ≤ M * (3/2 : ℝ)^n)
    {h : ι → K} (e : K) (he : ‖e‖ = 1) (normalized : ∀ a, ⟪e, h a⟫_ℂ = 1)
    (adj : ∀ n a, ‖adjoint (P a) (field P q hℓ n a)‖ ≤ ℓ * M * (3/4 : ℝ)^n)
    (defect : ∀ n a, ‖adjoint D (field P q hℓ n a) - h a‖ ≤ ℓ * M * (3/4 : ℝ)^n)
    {c : ι → ℂ} (mc : AEStronglyMeasurable c μ) (bc : ∀ a, ‖c a‖ ≤ Real.sqrt 2 * ℓ)
    (translate : ∀ a x, adjoint A x = adjoint (P a) x + c a • x) :
    ∃ Z : H, Tendsto (fun n => ∫ a, field P q hℓ n a ∂μ) atTop (𝓝 Z) ∧ ‖Z‖ ≤ 21 * M ∧
      ⟪D e, Z⟫_ℂ = (μ.real Set.univ : ℂ) ∧
      ‖adjoint A Z‖ ≤ Real.sqrt 2 * ℓ * (21 * M) := by
  have hint : ∀ n, Integrable (field P q hℓ n) μ := fun n =>
    (integrable_const _).mono' (meas n) (ae_of_all _ (bound n))
  obtain ⟨Z, hZ, hZb⟩ := weighted_limit hM mass gauss meas bound
    (f := fun _ => (1 : ℂ)) aestronglyMeasurable_const (fun _ => by simp)
  have hz : Tendsto (fun n => ∫ a, field P q hℓ n a ∂μ) atTop (𝓝 Z) := by
    unfold weighted at hZ
    simpa only [one_smul] using hZ
  refine ⟨Z, hz, hZb, ?_, ?_⟩
  · let L : H →L[ℂ] ℂ := innerSL ℂ (D e)
    have hconst : Tendsto (fun _ : ℕ => ∫ _ : ι, (1 : ℂ) ∂μ) atTop
        (𝓝 (μ.real Set.univ : ℂ)) := by
      simp [integral_const, Complex.real_smul]
    refine compare_integrals L (v := fun _ _ => (1 : ℂ)) (C := ℓ * M)
      hint (fun _ => integrable_const _) hz hconst (fun n a => ?_)
    change ‖⟪D e, field P q hℓ n a⟫_ℂ - 1‖ ≤ _
    rw [← adjoint_inner_right, ← normalized a, ← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [he, one_mul]
    exact defect n a
  · let d := Real.sqrt 2 * ℓ
    have hd : 0 < d := by unfold d; positivity
    let f : ι → ℂ := fun a => d⁻¹ • c a
    have mf : AEStronglyMeasurable f μ := mc.const_smul d⁻¹
    have bf : ∀ a, ‖f a‖ ≤ 1 := by
      intro a
      dsimp only [f]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd, mul_one]
      exact bc a
    obtain ⟨W, hW, hWb⟩ := weighted_limit hM mass gauss meas bound mf bf
    let v := fun (n : ℕ) (a : ι) => d • (f a • field P q hℓ n a)
    have hv : ∀ n, Integrable (v n) μ :=
      fun n => (weighted_integrable meas bound mf bf n).smul d
    have hw : Tendsto (fun n => ∫ a, v n a ∂μ) atTop (𝓝 (d • W)) := by
      simpa only [v, weighted, integral_smul] using hW.const_smul d
    have eq : adjoint A Z = d • W := by
      refine compare_integrals (adjoint A) (C := ℓ * M) hint hv hz hw (fun n a => ?_)
      dsimp only [v, f]
      rw [translate a, ← smul_assoc, smul_inv_smul₀ hd.ne', add_sub_cancel_right]
      exact adj n a
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hWb hd.le

/-- Continuity of the resolvent as a function of the operator. -/
def normalUnit (ht : 0 < t) : (H →L[ℂ] H)ˣ where
  val := normalOp A t
  inv := resolvent A ht
  val_inv := ContinuousLinearMap.ext (normal_resolvent A ht)
  inv_val := ContinuousLinearMap.ext (resolvent_normal A ht)

theorem continuous_resolvent (ht : 0 < t) :
    Continuous (fun T : H →L[ℂ] H => resolvent T ht) := by
  have he : (fun T : H →L[ℂ] H => resolvent T ht) =
      fun T => Ring.inverse (normalOp T t) := by
    funext T
    exact (Ring.inverse_unit (normalUnit T ht)).symm
  have ha : Continuous (fun T : H →L[ℂ] H => adjoint T) := adjoint.continuous
  have hn : Continuous (fun T : H →L[ℂ] H => normalOp T t) :=
    (ha.clm_comp continuous_id).add continuous_const
  rw [he, continuous_iff_continuousAt]
  intro T
  have hc : ContinuousAt Ring.inverse (normalOp T t) :=
    NormedRing.inverse_continuousAt (normalUnit T ht)
  exact hc.comp (f := fun S : H →L[ℂ] H => normalOp S t) (hn.continuousAt)

omit [MeasurableSpace ι] in
lemma continuous_field [TopologicalSpace ι] (hp : Continuous P) (hq : Continuous q)
    (hℓ : 0 < ℓ) (n : ℕ) : Continuous (field P q hℓ n) :=
  ((continuous_resolvent (radius_pos hℓ n)).comp hp).clm_apply hq

lemma shift_adj (z : ℂ) (x : H) :
    adjoint (shift A z) x = adjoint A x + star z • x := by
  unfold shift
  rw [map_add, map_smulₛₗ, adjoint_id]
  rfl

lemma shift_commutator
    (hcomm : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D)) (z : ℂ) :
    (adjoint (shift A z)).comp (shift A z) =
      (shift A z).comp (adjoint (shift A z)) + D.comp (adjoint D) := by
  ext x
  have he : adjoint A (A x) = A (adjoint A x) + D (adjoint D x) :=
    congrArg (fun L : H →L[ℂ] H => L x) hcomm
  simp only [add_apply, comp_apply, shift_adj, shift_apply, map_add, map_smul, smul_add, he]
  rw [smul_comm (star z) z x]
  abel

/-- Lemma 7.2 with c₂ = 21 √32.  Points of ι represent E ∩ Q, z gives
their displacements from a_Q, and μ is dm restricted to E ∩ Q and divided
by m(Q). The input 'slow' follows even from a lower factor 1/2 at each
dyadic step. No compactness or separability of either Hilbert space is used.

The two conclusions are the existence and bound for arbitrary weights,
and the two extra properties of the unweighted limit. -/
theorem averages [TopologicalSpace ι] [SecondCountableTopology ι] [OpensMeasurableSpace ι]
    (hcomm : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D))
    (hℓ : 0 < ℓ) (hm : 0 < m) (mass : μ.real Set.univ ≤ 1)
    {z : ι → ℂ} (cz : Continuous z) (bz : ∀ a, ‖z a‖ ≤ Real.sqrt 2 * ℓ)
    (gauss : Gaussian μ (fun a => shift A (z a)) hℓ)
    {h : ι → K} (ch : Continuous h)
    (e : K) (he : ‖e‖ = 1) (normalized : ∀ a, ⟪e, h a⟫_ℂ = 1)
    (initial : ∀ a, m ≤ b (shift A (z a)) hℓ (D e))
    (slow : ∀ a (n : ℕ), b (shift A (z a)) (radius_pos hℓ n) (D e) * (4/9 : ℝ) ≤
      b (shift A (z a)) (radius_pos hℓ (n+1)) (D e))
    (dual : ∀ a (n : ℕ), ⟪invJ (shift A (z a)) D (radius_pos hℓ n) (h a), h a⟫_ℝ ≤
      32 / ⟪J (shift A (z a)) D (radius_pos hℓ n) e, e⟫_ℝ) :
    let P := fun a => shift A (z a)
    let q := fun a => D (h a)
    let B := 21 * Real.sqrt (32 / m)
    (∀ f : ι → ℂ, AEStronglyMeasurable f μ → (∀ a, ‖f a‖ ≤ 1) →
      ∃ Z : H, Tendsto (weighted μ P q hℓ f) atTop (𝓝 Z) ∧ ‖Z‖ ≤ B) ∧
    (∃ Z : H, Tendsto (fun n => ∫ a, field P q hℓ n a ∂μ) atTop (𝓝 Z) ∧ ‖Z‖ ≤ B ∧
      ⟪D e, Z⟫_ℂ = (μ.real Set.univ : ℂ) ∧ ‖adjoint A Z‖ ≤ Real.sqrt 2 * ℓ * B) := by
  let P := fun a => shift A (z a)
  let q := fun a => D (h a)
  let M := Real.sqrt (32 / m)
  have hm0 : 0 ≤ M := Real.sqrt_nonneg _
  have cp : Continuous P := continuous_const.add (cz.smul continuous_const)
  have cq : Continuous q := D.continuous.comp ch
  have meas : ∀ n, AEStronglyMeasurable (field P q hℓ n) μ := fun n =>
    (continuous_field cp cq hℓ n).aestronglyMeasurable
  have hb := fun a => field_bounds (P a) D hℓ hm0 (h a) (shift_commutator A D hcomm (z a))
    (geometric_dual (P a) D hℓ hm e (h a) he (initial a) (slow a) (dual a))
  have bound : ∀ n a, ‖field P q hℓ n a‖ ≤ M * (3/2 : ℝ)^n := fun n a => (hb a n).1
  refine ⟨fun f mf bf => weighted_limit hm0 mass gauss meas bound mf bf, ?_⟩
  let c := fun a => -star (z a)
  have mc : AEStronglyMeasurable c μ := cz.star.neg.aestronglyMeasurable
  have bc : ∀ a, ‖c a‖ ≤ Real.sqrt 2 * ℓ := fun a => by simpa [c] using bz a
  refine mean_properties A D hm0 mass gauss meas bound e he normalized
    (fun n a => (hb a n).2.1) (fun n a => (hb a n).2.2) mc bc ?_
  intro a x
  dsimp only [P, c]
  rw [shift_adj, neg_smul, add_neg_cancel_right]

open scoped NNReal

omit [IsFiniteMeasure μ] in
/-- Transfer the unnormalized square-resolvent estimate (3.3) to the form
used in 'averages'. For a square, c = 1 / m(Q) and c ℓ² = π ≤ 4. -/
theorem gaussian_of_square_bound (c : ℝ≥0) (hℓ : 0 < ℓ) (hc : (c : ℝ) * ℓ^2 ≤ 4)
    (hsq : ∀ (n : ℕ) (w : H),
      MemLp (fun a => resolvent (P a) (radius_pos hℓ n) w) 2 μ ∧
      (∫ a, ‖resolvent (P a) (radius_pos hℓ n) w‖^2 ∂μ) ≤ (‖w‖ / radius ℓ n)^2) :
    Gaussian (c • μ) P hℓ := by
  intro n w hw
  let t := radius ℓ n
  have ht : 0 < t := radius_pos hℓ n
  let V := fun a => resolvent (P a) ht w
  have hv : MemLp V (↑(2 : ℕ)) μ := by simpa [V] using (hsq n w).1
  have hi : Integrable (fun a => ‖V a‖^2) μ := hv.integrable_norm_pow (by decide)
  have hineq : (∫ a, ‖V a‖^2 ∂μ) ≤ (1 / t)^2 := by
    simpa only [hw] using (hsq n w).2
  change Integrable (fun a => (ℓ * t * ‖V a‖)^2) (c • μ) ∧
    (∫ a, (ℓ * t * ‖V a‖)^2 ∂(c • μ)) ≤ 4
  simp only [mul_pow]
  refine ⟨(hi.const_mul _).smul_measure_nnreal, ?_⟩
  rw [integral_smul_nnreal_measure, integral_const_mul, NNReal.smul_def, smul_eq_mul]
  calc
    _ ≤ (c : ℝ) * (ℓ^2 * t^2 * (1 / t)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hineq (by positivity)) (by positivity)
    _ = (c : ℝ) * ℓ^2 := by
      rw [mul_assoc (ℓ^2), ← mul_pow, one_div, mul_inv_cancel₀ ht.ne', one_pow, mul_one]
    _ ≤ 4 := hc

omit [IsFiniteMeasure μ] [CompleteSpace H] in
/-- Consistency (7.12) for any finite partition, expressed as equality of
the parent measure with the weighted sum of the child measures. -/
theorem consistent {κ : Type*} (s : Finset κ) (ν : κ → Measure ι) (c : κ → ℝ≥0)
    (partition : μ = ∑ i ∈ s, c i • ν i)
    (u : ℕ → ι → H) (integrable : ∀ n i, Integrable (u n) (ν i))
    (Z : H) (Zchild : κ → H)
    (parent : Tendsto (fun n => ∫ a, u n a ∂μ) atTop (𝓝 Z))
    (children : ∀ i, Tendsto (fun n => ∫ a, u n a ∂(ν i)) atTop (𝓝 (Zchild i))) :
    Z = ∑ i ∈ s, c i • Zchild i := by
  apply tendsto_nhds_unique parent
  have steps : ∀ n, (∫ a, u n a ∂μ) = ∑ i ∈ s, c i • ∫ a, u n a ∂(ν i) := by
    intro n
    rw [partition, integral_finsetSum_measure (fun i _ => (integrable n i).smul_measure_nnreal)]
    simp only [integral_smul_nnreal_measure]
  simp_rw [steps]
  exact tendsto_finsetSum _ (fun i _ => (children i).const_smul (c i))

end Hyponormal.Correction
