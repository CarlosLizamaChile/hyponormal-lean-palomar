module

public import Hyponormal.RegularKernel

@[expose] public section


/-! # The regular part of the four-dimensional Newton potential

At a fixed positive scale the regularized Newton kernel is bounded,
while the tent kernel has compact support. Uniform local domination gives
continuity of both convolutions, with only local integrability of the
tested function. The measure integrated against the regularized Newton
kernel is finite, but may charge the plane.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal
namespace Hyponormal.Riesz

variable {s z : ℝ} {f : P → ℝ}

private lemma q_left_continuous (y : P) : Continuous (fun x => q x y) := by
  unfold q
  fun_prop

/-- A global bound on the regularization, including the pole itself. -/
lemma F_norm_bound (hs : 0 < s) (hz : 0 ≤ z) : ‖F s z‖ ≤ 3 / s := by
  unfold F
  split_ifs with h
  · have hp : 0 ≤ 3*s^2-3*s*z+z^2 := by
      nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr h),sq_nonneg z]
    rw [Real.norm_of_nonneg (div_nonneg hp (by positivity))]
    calc
      _ ≤ 3*s^2/s^3 := div_le_div_of_nonneg_right (by
        nlinarith only [mul_nonneg hz (sub_nonneg.mpr h),mul_nonneg hs.le hz])
          (by positivity)
      _ = 3 / s := by field_simp
  · have hsz := (not_le.mp h).le
    rw [Real.norm_of_nonneg (by have := hs.trans_le hsz; positivity : 0 ≤ 1/z)]
    exact (one_div_le_one_div_of_le hs hsz).trans (div_le_div_of_nonneg_right (by norm_num) hs.le)

lemma G_norm_bound (hs : 0 < s) (hz : 0 ≤ z) : ‖G s z‖ ≤ 24 * s / s^3 := by
  unfold G
  have h : 0 ≤ max (s-z) 0 := le_max_right _ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (max_le (sub_le_self _ hz) hs.le) (by norm_num))
    (by positivity)

/-- A single closed ball dominates all translated supports with centres
at distance at most one from x₀. -/
private def majorant (f : P → ℝ) (s : ℝ) (x₀ : P) :=
  (closedBall x₀ (Real.sqrt s + 1)).indicator (fun y => ‖f y‖ * (24 * s / s^3))

private lemma majorant_bound (f : P → ℝ) (hs : 0 < s) {x x₀ : P}
    (hx : dist x x₀ ≤ 1) (y : P) :
    ‖f y * G s (q x y)‖ ≤ majorant f s x₀ y := by
  unfold majorant
  by_cases hy : y ∈ closedBall x₀ (Real.sqrt s + 1)
  · rw [indicator_of_mem hy, norm_mul]
    exact mul_le_mul_of_nonneg_left (G_norm_bound hs (q_nonneg x y)) (norm_nonneg _)
  · have hq : s < q x y := by
      by_contra! h
      have hd := Real.le_sqrt_of_sq_le ((dist_sq_le_q x y).trans h)
      rw [dist_comm] at hd
      exact hy (mem_closedBall.mpr ((dist_triangle y x x₀).trans (add_le_add hd hx)))
    rw [indicator_of_notMem hy,G,max_eq_right (sub_nonpos.mpr hq.le)]
    simp

private lemma majorant_integrable {ν : Measure P} (hf : LocallyIntegrable f ν)
    (s : ℝ) (x₀ : P) : Integrable (majorant f s x₀) ν := by
  unfold majorant
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  have h : Integrable f (ν.restrict (closedBall x₀ (Real.sqrt s + 1))) :=
    hf.integrableOn_isCompact (isCompact_closedBall _ _)
  exact h.norm.mul_const _

theorem integrable_mul_G {ν : Measure P} (hf : LocallyIntegrable f ν)
    (hs : 0 < s) (x : P) : Integrable (fun y => f y * G s (q x y)) ν := by
  exact (majorant_integrable hf s x).mono'
    (hf.aestronglyMeasurable.mul ((G_continuous s).comp (q_continuous x)).aestronglyMeasurable)
    (ae_of_all ν (majorant_bound f hs (by simp : dist x x ≤ 1)))

theorem continuous_integral_mul_G {ν : Measure P} (hf : LocallyIntegrable f ν)
    (hs : 0 < s) : Continuous (fun x : P => ∫ y, f y * G s (q x y) ∂ν) := by
  refine continuous_iff_continuousAt.mpr (fun x₀ => ?_)
  refine continuousAt_of_dominated (F := fun x y => f y * G s (q x y)) ?_ ?_
    (majorant_integrable hf s x₀) ?_
  · exact Eventually.of_forall fun x => (integrable_mul_G hf hs x).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds x₀ (by norm_num : (0:ℝ)<1)] with x hx
    exact ae_of_all ν (majorant_bound f hs (mem_closedBall.mp hx))
  · exact ae_of_all ν fun y =>
      (continuous_const.mul ((G_continuous s).comp (q_left_continuous y))).continuousAt

variable (μ : Measure P) [IsFiniteMeasure μ]

theorem integrable_F (hs : 0 < s) (x : P) :
    Integrable (fun y => F s (q x y)) μ := by
  exact (integrable_const (μ := μ) (3/s)).mono'
    ((F_continuous hs).comp (q_continuous x)).aestronglyMeasurable
    (ae_of_all μ (fun y => F_norm_bound hs (q_nonneg x y)))

theorem continuous_integral_F (hs : 0 < s) :
    Continuous (fun x : P => ∫ y, F s (q x y) ∂μ) := by
  refine continuous_of_dominated (F := fun x y => F s (q x y))
    (fun x => (integrable_F μ hs x).aestronglyMeasurable)
    (fun x => ae_of_all μ (fun y => F_norm_bound hs (q_nonneg x y)))
    (integrable_const (μ := μ) (3/s)) ?_
  exact ae_of_all μ fun y => (F_continuous hs).comp (q_left_continuous y)

theorem continuous_remainder_scale {ν : Measure P} (hf : LocallyIntegrable f ν)
    (hs : 0 < s) :
    Continuous (fun x : P =>
      (∫ y, f y * G s (q x y) ∂ν) - (∫ y, F s (q x y) ∂μ)) :=
  (continuous_integral_mul_G hf hs).sub (continuous_integral_F μ hs)

theorem continuous_remainder (hf : LocallyIntegrable f volume) :
    Continuous (fun x : P =>
      (∫ y, f y * G 1 (q x y) ∂volume) - (∫ y, F 1 (q x y) ∂μ)) :=
  continuous_remainder_scale μ hf zero_lt_one

end Hyponormal.Riesz
