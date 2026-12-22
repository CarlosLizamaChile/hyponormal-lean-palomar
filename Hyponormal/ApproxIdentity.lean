module

public import Hyponormal.RegularKernel
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section


/-! # Approximation of an integrable potential at a continuity point

The regularized Laplacians are translated and scaled copies of a single
nonnegative compactly supported kernel. Their common positive mass is
computed up to its numerical normalization, which cancels on rescaling
the representing measure. No continuity away from the point is needed.
-/
open Filter Topology Set MeasureTheory Metric
noncomputable section

namespace Hyponormal.ApproxIdentity
open Riesz

/-- Four-dimensional mass with Lebesgue measure on ℂ × ℂ. -/
def mass : ℝ := ∫ y : P, G 1 (q 0 y)

lemma nonneg {s : ℝ} (hs : 0 < s) (x y : P) : 0 ≤ G s (q x y) := by
  unfold G
  positivity

lemma support {s : ℝ} (x y : P) (h : Real.sqrt s < dist y x) :
    G s (q x y) = 0 := by
  have e : s ≤ q x y := by
    by_contra! he
    apply (not_le_of_gt h)
    rw [dist_comm]
    exact Real.le_sqrt_of_sq_le ((dist_sq_le_q x y).trans he.le)
  rw [G,max_eq_right (sub_nonpos.mpr e),mul_zero,zero_div]

lemma compact (s : ℝ) (x : P) :
    HasCompactSupport (fun y => G s (q x y)) := by
  apply HasCompactSupport.intro (isCompact_closedBall x (Real.sqrt s))
  intro y hy
  exact support x y (lt_of_not_ge hy)

lemma integrable (s : ℝ) (x : P) :
    Integrable (fun y => G s (q x y)) :=
  ((G_continuous s).comp (q_continuous x)).integrable_of_hasCompactSupport (compact s x)

lemma integrable_mul (s : ℝ) (x : P) {f : P → ℝ} (hf : LocallyIntegrable f volume) :
    Integrable (fun y => f y * G s (q x y)) :=
  hf.integrable_smul_right_of_hasCompactSupport
    ((G_continuous s).comp (q_continuous x)) (compact s x)

theorem mass_pos : 0 < mass := by
  apply integral_pos_of_integrable_nonneg_ne_zero (f := fun y => G 1 (q 0 y)) (x := (0:P))
    ((G_continuous 1).comp (q_continuous 0)) (integrable 1 0) (nonneg zero_lt_one 0)
  norm_num [q,G]

lemma scale {s : ℝ} (hs : 0 < s) (x y : P) :
    G s (q x (x + Real.sqrt s • y)) = (s^2)⁻¹ * G 1 (q 0 y) := by
  have he : q x (x + Real.sqrt s • y) = s * q 0 y := by
    simp only [q, Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,
      Prod.snd_zero, zero_sub, sub_add_cancel_left, norm_neg, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hs.le, mul_add]
  have hh : max (s - s * q 0 y) 0 = s * max (1 - q 0 y) 0 := by
    rw [mul_max_of_nonneg _ _ hs.le, mul_sub,mul_one,mul_zero]
  rw [he,G,G,hh]
  field_simp

theorem integral_G {s : ℝ} (hs : 0 < s) (x : P) :
    (∫ y, G s (q x y)) = mass := by
  have : (volume : Measure P).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) (volume : Measure ℂ)
  have e := Measure.integral_comp_smul_of_nonneg (volume : Measure P)
    (fun y => G s (q x (x + y))) (Real.sqrt s) (hR := Real.sqrt_nonneg s)
  have hd : Module.finrank ℝ P = 4 := by
    rw [Module.finrank_prod,Complex.finrank_real_complex]
  have hr : Real.sqrt s ^ 4 = s^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt hs.le]
  simp only [scale hs,integral_const_mul,hd,hr,smul_eq_mul] at e
  rw [integral_add_left_eq_self (fun y => G s (q x y)) x] at e
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hs.ne')) e.symm

lemma estimate (x : P) {f : P → ℝ} (hf : LocallyIntegrable f volume)
    {s : ℝ} (hs : 0 < s) {δ : ℝ}
    (h : ∀ y : P, dist y x ≤ Real.sqrt s → dist (f y) (f x) ≤ δ) :
    dist (∫ y, f y * G s (q x y)) (mass * f x) ≤ δ * mass := by
  have hm : mass * f x = ∫ y, f x * G s (q x y) := by
    rw [integral_const_mul, integral_G hs,mul_comm]
  rw [dist_eq_norm,hm, ← integral_sub (integrable_mul s x hf) ((integrable s x).const_mul (f x))]
  have hg := (integrable s x).const_mul δ
  calc
    _ ≤ ∫ y, δ * G s (q x y) := by
      apply norm_integral_le_of_norm_le hg
      apply ae_of_all
      intro y
      by_cases he : dist y x ≤ Real.sqrt s
      · have hy := h y he
        rw [dist_eq_norm] at hy
        rw [← sub_mul,norm_mul,Real.norm_of_nonneg (nonneg hs x y)]
        exact mul_le_mul_of_nonneg_right hy (nonneg hs x y)
      · rw [support x y (lt_of_not_ge he),mul_zero,mul_zero,sub_self,norm_zero,mul_zero]
    _ = _ := by rw [integral_const_mul,integral_G hs]

theorem tendsto (x : P) (f : P → ℝ) (hf : LocallyIntegrable f volume)
    (hc : ContinuousAt f x) :
    Tendsto (fun s : ℝ => ∫ y, f y * G s (q x y)) (𝓝[>] 0) (𝓝 (mass * f x)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  have hp := mass_pos
  let δ := (ε/2) / mass
  have hd : 0 < δ := div_pos (half_pos hε) hp
  obtain ⟨r,hr,he⟩ := Metric.continuousAt_iff.mp hc δ hd
  filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos hr)] with s hs
  have hs' := (Real.sqrt_lt hs.1.le hr.le).mpr hs.2
  refine lt_of_le_of_lt (estimate x hf hs.1 (fun _ hy => (he (hy.trans_lt hs')).le)) ?_
  rw [show δ * mass = ε/2 from div_mul_cancel₀ _ hp.ne']
  exact half_lt_self hε

theorem approximate : ∃ C : ℝ, 0 < C ∧ ∀ (x : P) (f : P → ℝ),
    LocallyIntegrable f volume → ContinuousAt f x →
    Tendsto (fun s : ℝ => ∫ y, f y * G s (q x y)) (𝓝[>] 0) (𝓝 (C * f x)) :=
  ⟨mass,mass_pos,tendsto⟩
end Hyponormal.ApproxIdentity
