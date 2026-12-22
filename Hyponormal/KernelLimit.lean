module

public import Hyponormal.RegularKernel
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Hyponormal.Riesz

/-!
# Removal of the regularization in the Newton potential

A finite limit of the regularized potentials first rules out an atom
at the evaluation point. On the increasing exterior regions the regularized
kernel is exactly the Newton kernel. The bounded-integral criterion gives
its integrability, after which dominated convergence identifies the limit.
-/

variable {s t z : ℝ}

lemma regularized_nonneg (hs : 0 < s) (hz : 0 ≤ z) : 0 ≤ F s z := by
  unfold F
  split_ifs with h
  · apply div_nonneg _ (by positivity)
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h), sq_nonneg z]
  · positivity

lemma regularized_bound (hs : 0 < s) (hz : 0 ≤ z) : F s z ≤ 3/s := by
  unfold F
  split_ifs with h
  · calc
      _ ≤ 3*s^2 / s^3 := div_le_div_of_nonneg_right
        (by nlinarith [mul_nonneg hz (sub_nonneg.mpr h)]) (by positivity)
      _ = 3/s := by field_simp
  · exact (one_div_le_one_div_of_le hs (le_of_not_ge h)).trans
      (div_le_div_of_nonneg_right (by norm_num) hs.le)

lemma regularized_zero (hs : 0 < s) : F s 0 = 3/s := by
  rw [F, ite_eq_left hs.le]
  field_simp
  ring

lemma regularized_identity (hs : 0 < s) (hz : z ≤ s) :
    F s z * z = 1 - (1 - z/s)^3 := by
  rw [F, ite_eq_left hz]
  field_simp
  ring

lemma regularized_majorized (hs : 0 < s) (hz : 0 < z) : F s z ≤ 1/z := by
  by_cases h : z ≤ s
  · rw [le_div_iff₀ hz, regularized_identity hs h]
    exact sub_le_self _ (pow_nonneg (sub_nonneg.mpr ((div_le_one hs).mpr h)) _)
  · exact (ite_eq_right h : F s z = 1 / z).le

/-- The regularized kernels increase monotonically to the Newton kernel
when s decreases to zero, except for its conventional value at the pole. -/
lemma regularized_anti (hs : 0 < s) (hst : s ≤ t) (hz : 0 ≤ z) : F t z ≤ F s z := by
  have ht := hs.trans_le hst
  rcases hz.eq_or_lt with rfl|hz
  · rw [regularized_zero hs, regularized_zero ht]
    exact div_le_div_of_nonneg_left (by norm_num) hs hst
  by_cases h : z ≤ s
  · apply le_of_mul_le_mul_right _ hz
    rw [regularized_identity hs h, regularized_identity ht (h.trans hst)]
    exact sub_le_sub_left (pow_le_pow_left₀
      (sub_nonneg.mpr ((div_le_one hs).mpr h))
      (sub_le_sub_left (div_le_div_of_nonneg_left hz.le hs hst) _) _) _
  · rw [show F s z = 1/z from ite_eq_right h]
    exact regularized_majorized ht hz

lemma kernel_measurable (x : P) (s : ℝ) : Measurable (fun y => F s (q x y)) := by
  have h := (q_continuous x).measurable
  unfold F
  apply Measurable.ite (measurableSet_le h measurable_const)
  · exact ((measurable_const.sub (measurable_const.mul h)).add
      (h.pow_const 2)).div measurable_const
  · exact measurable_const.div h

theorem kernel_integrable (μ : Measure P) [IsFiniteMeasure μ] (x : P) {s : ℝ} (hs : 0 < s) :
    Integrable (fun y => F s (q x y)) μ := by
  apply (integrable_const (3 / s)).mono' (kernel_measurable x s).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (regularized_nonneg hs (q_nonneg x y))]
  exact regularized_bound hs (q_nonneg x y)

variable {μ : Measure P} [IsFiniteMeasure μ] {b : ℝ}

/-- The pole has zero mass, since any mass there contributes 3/s times
its size to the regularized integral. -/
theorem kernel_no_atom (x : P)
    (ht : Tendsto (fun s => ∫ y, F s (q x y) ∂μ) (𝓝[>] 0) (𝓝 b)) :
    ∀ᵐ y ∂μ, 0 < q x y := by
  let E := {y | ¬ 0 < q x y}
  have hm : MeasurableSet E :=
    (measurableSet_lt measurable_const (q_continuous x).measurable).compl
  have hl : Tendsto (fun s => s * ∫ y, F s (q x y) ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_mul] using hi.mul ht
  have he : 3 * μ.real E ≤ 0 := by
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    have hc : (∫ y in E, F s (q x y) ∂μ) = μ.real E * (3/s) := by
      rw [← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_congr_fun hm ?_
      intro y hy
      have hy' := le_antisymm (le_of_not_gt hy) (q_nonneg x y)
      change F s (q x y) = 3/s
      rw [hy', regularized_zero hs]
    calc
      _ = s * ∫ y in E, F s (q x y) ∂μ := by rw [hc]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral (kernel_integrable μ x hs)
          (ae_of_all _ fun y => regularized_nonneg hs (q_nonneg x y))) hs.le
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_lt_top μ E).ne).mp
    (le_antisymm (by linarith only [he]) measureReal_nonneg))

/-- Bounded regularized potentials control the Newton integral on the
complement of every small ball, which is sufficient for integrability. -/
theorem newton_integrable (x : P)
    (ht : Tendsto (fun s => ∫ y, F s (q x y) ∂μ) (𝓝[>] 0) (𝓝 b)) :
    Integrable (fun y => 1 / q x y) μ := by
  let S := fun s : ℝ => {y | 0 < s ∧ s < q x y}
  have hcover : AECover μ (𝓝[>] (0:ℝ)) S := by
    constructor
    · filter_upwards [kernel_no_atom x ht] with y hy
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
        with s hs hs'
      exact ⟨hs,hs'⟩
    · intro s
      exact (MeasurableSet.const (0 < s)).inter
        (measurableSet_lt measurable_const (q_continuous x).measurable)
  have heq (s : ℝ) :
      EqOn (fun y => F s (q x y)) (fun y => 1 / q x y) (S s) :=
    fun _ hy => ite_eq_right (not_le_of_gt hy.2)
  obtain ⟨M,hM⟩ := ht.isBoundedUnder_le
  refine hcover.integrable_of_integral_bounded_of_nonneg_ae M ?_
    (ae_of_all μ fun y => one_div_nonneg.mpr (q_nonneg x y)) ?_
  · intro s
    by_cases hs : 0 < s
    · exact (kernel_integrable μ x hs).integrableOn.congr_fun (heq s) (hcover.measurableSet s)
    · have h : S s = ∅ := by ext y; simp [S, hs]
      rw [h]
      exact integrableOn_empty
  · filter_upwards [self_mem_nhdsWithin, hM] with s hs hs'
    rw [← setIntegral_congr_fun (hcover.measurableSet s) (heq s)]
    exact (setIntegral_le_integral (kernel_integrable μ x hs)
      (ae_of_all μ fun y => regularized_nonneg hs (q_nonneg x y))).trans hs'

/-- Convergence for all positive real parameters s approaching zero. -/
theorem kernel_limit (x : P)
    (ht : Tendsto (fun s => ∫ y, F s (q x y) ∂μ) (𝓝[>] 0) (𝓝 b)) :
    Integrable (fun y => 1 / q x y) μ ∧ (∫ y, 1 / q x y ∂μ) = b := by
  have hi := newton_integrable x ht
  have hq := kernel_no_atom x ht
  refine ⟨hi, tendsto_nhds_unique ?_ ht⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun y => 1 / q x y)
    (Eventually.of_forall fun s => (kernel_measurable x s).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hq] with y hy
    rw [Real.norm_of_nonneg (regularized_nonneg hs hy.le)]
    exact regularized_majorized hs hy
  · filter_upwards [hq] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)] with s hs
    exact (ite_eq_right (not_le_of_gt hs) : F s (q x y) = 1 / q x y).symm

/-- Restoring the fixed kernel subtracted to create a compactly supported
test function. -/
theorem kernel_difference_limit (x : P)
    (ht : Tendsto (fun s => ∫ y, F s (q x y) - F 1 (q x y) ∂μ) (𝓝[>] 0) (𝓝 b)) :
    Integrable (fun y => 1 / q x y) μ ∧
      (∫ y, 1 / q x y ∂μ) = b + ∫ y, F 1 (q x y) ∂μ := by
  apply kernel_limit
  refine (ht.add_const (∫ y, F 1 (q x y) ∂μ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [integral_sub (kernel_integrable μ x hs) (kernel_integrable μ x zero_lt_one),
    sub_add_cancel]

end Hyponormal.Riesz
