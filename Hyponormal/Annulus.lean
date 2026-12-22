module

public import Hyponormal.Gaussian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


noncomputable section
open Metric Set MeasureTheory Filter
open scoped ENNReal Topology
namespace Hyponormal.Annulus
open Gaussian

/-!
# Annular tests for the two Cauchy identities of Proposition 3.3

The test is z-q on a compact annulus about q. All nonconstant radial
Laurent moments vanish by rotation invariance of normalized area. We
integrate the geometric series on both components of the complement.
-/

variable {q w : ℂ} {r R : ℝ}

theorem annulus_finite (q : ℂ) (r R : ℝ) :
    IsFiniteMeasure (area.restrict (closedBall q R \ ball q r)) := by
  apply isFiniteMeasure_restrict.mpr
  unfold area
  rw [smul_apply, smul_eq_mul]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (((isCompact_closedBall q R).diff isOpen_ball).measure_lt_top)).ne

/-- A rotation about q preserves normalized area restricted to the annulus. -/
theorem rotated (q : ℂ) (r R : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    MeasurePreserving (fun z => q + c * (z-q))
      (area.restrict (closedBall q R \ ball q r)) (area.restrict (closedBall q R \ ball q r)) := by
  let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  have h0 : MeasurePreserving (fun z => q + c * (z-q)) volume volume :=
    (measurePreserving_add_left volume q).comp
      ((rotation u).measurePreserving.comp (measurePreserving_sub_right volume q))
  have h : MeasurePreserving (fun z => q + c * (z-q)) area area :=
    h0.smul_measure (ENNReal.ofReal (1 / Real.pi))
  have he : (fun z => q + c * (z-q)) ⁻¹' (closedBall q R \ ball q r) =
      closedBall q R \ ball q r := by
    ext z
    simp only [mem_preimage, Set.mem_sdiff, mem_closedBall, mem_ball, dist_eq_norm,
      add_sub_cancel_left, norm_mul, hc, one_mul]
  have hp := h.restrict_preimage
    (s := closedBall q R \ ball q r) (measurableSet_closedBall.diff measurableSet_ball)
  rwa [he] at hp

theorem moment (q : ℂ) (r R : ℝ) {f : ℂ → ℂ} (hf : Measurable f)
    (hrot : ∀ c : ℂ, ‖c‖ = 1 → ∃ d : ℂ, ‖d‖ = 1 ∧
      ∀ z, f (q + d * (z-q)) = c * f z)
    {n : ℕ} (hn : 0 < n) :
    (∫ z in closedBall q R \ ball q r, f z ^ n ∂area) = 0 := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1:ℂ) hn
  have hc' : ‖c‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne').mp
    rw [← norm_pow, hc, norm_neg, norm_one, one_pow]
  obtain ⟨d,hd,hd'⟩ := hrot c hc'
  have hm := rotated q r R hd
  have h := integral_map (μ := area.restrict (closedBall q R \ ball q r)) hm.measurable.aemeasurable (hf.pow_const n).aestronglyMeasurable
  rw [hm.map_eq] at h
  simp only [hd',mul_pow,hc,neg_one_mul, integral_neg] at h
  exact CharZero.eq_neg_self_iff.mp h

theorem geometric_integral (q : ℂ) (r R : ℝ) {f : ℂ → ℂ} (hf : Measurable f)
    (hrot : ∀ c : ℂ, ‖c‖ = 1 → ∃ d : ℂ, ‖d‖ = 1 ∧
      ∀ z, f (q + d * (z-q)) = c * f z)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hb : ∀ z ∈ closedBall q R \ ball q r, ‖f z‖ ≤ t) (k : ℕ) :
    (∫ z in closedBall q R \ ball q r, f z ^ k / (1 - f z) ∂area) =
      ∫ z in closedBall q R \ ball q r, f z ^ k ∂area := by
  let K := closedBall q R \ ball q r
  have hK : MeasurableSet K := measurableSet_closedBall.diff measurableSet_ball
  have := annulus_finite q r R
  have hs : HasSum (fun n : ℕ => ∫ z in K, f z ^ (k+n) ∂area)
      (∫ z in K, f z ^ k / (1 - f z) ∂area) := by
    refine hasSum_integral_of_dominated_convergence
      (F := fun n z => f z ^ (k+n)) (fun n _ => t^k*t^n)
      (fun n => (hf.pow_const _).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem hK] with z hz
      rw [norm_pow, ← pow_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz) _
    · exact ae_of_all _ fun _ => (summable_geometric_of_lt_one ht ht').mul_left _
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem hK] with z hz
      simpa only [pow_add, div_eq_mul_inv] using
        (hasSum_geometric_of_norm_lt_one ((hb z hz).trans_lt ht')).mul_left (f z ^ k)
  have hs' : HasSum (fun n : ℕ => ∫ z in K, f z ^ (k+n) ∂area)
      (∫ z in K, f z ^ k ∂area) := by
    simpa only [add_zero] using
      (hasSum_single (f := fun n : ℕ => ∫ z in K, f z ^ (k+n) ∂area) 0
        (fun n hn => moment q r R hf hrot (Nat.add_pos_right k (Nat.pos_of_ne_zero hn))))
  exact hs.unique hs'

/-- Outside the outer circle the annular Cauchy test has zero mean. -/
theorem outer (hr : 0 < r) (hrR : r < R) (hw : R < ‖w-q‖) :
    (∫ z in closedBall q R \ ball q r, (z-q)/(w-z) ∂area) = 0 := by
  let f : ℂ → ℂ := fun z => (z-q)/(w-q)
  have hp := (hr.trans hrR).trans hw
  have hf : Measurable f := (measurable_id.sub measurable_const).div measurable_const
  have hrot : ∀ c : ℂ, ‖c‖ = 1 → ∃ d : ℂ, ‖d‖ = 1 ∧
      ∀ z, f (q + d * (z-q)) = c * f z := by
    intro c hc
    refine ⟨c,hc,fun z => ?_⟩
    unfold f
    rw [add_sub_cancel_left, mul_div_assoc]
  have hb : ∀ z ∈ closedBall q R \ ball q r, ‖f z‖ ≤ R / ‖w-q‖ := by
    intro z hz
    have h := mem_closedBall.mp hz.1
    rw [dist_eq_norm] at h
    unfold f
    rw [norm_div]
    exact div_le_div_of_nonneg_right h hp.le
  have hg := geometric_integral q r R hf hrot
    (div_nonneg (hr.trans hrR).le hp.le) ((div_lt_one hp).mpr hw) hb 1
  simp only [pow_one] at hg
  have h0 := moment q r R hf hrot (by decide : 0 < 1)
  simp only [pow_one] at h0
  refine Eq.trans ?_ (hg.trans h0)
  refine setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_ball) ?_
  intro z _
  have hn : w-q ≠ 0 := norm_pos_iff.mp hp
  dsimp only [f]
  rw [one_sub_div hn, sub_sub_sub_cancel_right, div_div_div_cancel_right₀ hn]

/-- Inside the inner circle the mean of the same test is exactly -1. -/
theorem inner (hr : 0 < r) (_hrR : r < R) (hw : ‖w-q‖ < r) :
    (∫ z in closedBall q R \ ball q r, (z-q)/(w-z) ∂area) =
      -(area.real (closedBall q R \ ball q r) : ℂ) := by
  let f : ℂ → ℂ := fun z => (w-q)/(z-q)
  have hf : Measurable f := measurable_const.div (measurable_id.sub measurable_const)
  have hrot : ∀ c : ℂ, ‖c‖ = 1 → ∃ d : ℂ, ‖d‖ = 1 ∧
      ∀ z, f (q + d * (z-q)) = c * f z := by
    intro c hc
    refine ⟨c⁻¹,by rw [norm_inv,hc,inv_one],fun z => ?_⟩
    unfold f
    rw [add_sub_cancel_left, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hble (z : ℂ) (hz : z ∈ closedBall q R \ ball q r) : r ≤ ‖z-q‖ := by
    rw [← dist_eq_norm]
    exact le_of_not_gt fun hh => hz.2 (mem_ball.mpr hh)
  have hb : ∀ z ∈ closedBall q R \ ball q r, ‖f z‖ ≤ ‖w-q‖ / r := by
    intro z hz
    unfold f
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr (hble z hz)
  have hg := geometric_integral q r R hf hrot
    (div_nonneg (norm_nonneg _) hr.le) ((div_lt_one hr).mpr hw) hb 0
  simp only [pow_zero, setIntegral_const, Complex.real_smul, mul_one] at hg
  rw [← hg, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_closedBall.diff measurableSet_ball) ?_
  intro z hz
  have hn := norm_pos_iff.mp (hr.trans_le (hble z hz))
  dsimp only [f]
  rw [one_sub_div hn, sub_sub_sub_cancel_right, one_div, inv_div, ← div_neg,
      neg_sub]

end Hyponormal.Annulus
