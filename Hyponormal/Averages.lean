module

public import Hyponormal.Correction
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace Hyponormal.Average
open Correction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}
attribute [local instance] InnerProductSpace.complexToReal

open ContinuousLinearMap
local notation "Op" => (H →L[ℂ] H)

/-- Resolvent identity for the actual positive normal operator. -/
theorem res_diff (A : Op) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (x : H) :
    resolvent A ht x - resolvent A hr x =
      (r^2-t^2) • resolvent A ht (resolvent A hr x) := by
  apply (normal_bijective A ht).1
  rw [map_sub, normal_resolvent, map_smul_of_tower, normal_resolvent]
  have h := normal_resolvent A hr x
  rw [normalOp_apply] at h ⊢
  conv_lhs => lhs; rw [← h]
  rw [sub_smul]
  abel

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem holder_norm {g v : α → H} (hg : MemLp g 2 μ) (hv : MemLp v 2 μ) :
    (∫ a, ‖g a‖ * ‖v a‖ ∂μ) ≤
      Real.sqrt (∫ a, ‖g a‖^2 ∂μ) * Real.sqrt (∫ a, ‖v a‖^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun a => ‖g a‖) (g := fun a => ‖v a‖) Real.HolderConjugate.two_two
    (ae_of_all μ fun _ => norm_nonneg _) (ae_of_all μ fun _ => norm_nonneg _)
    (by simpa using hg.norm) (by simpa using hv.norm)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

/-- Form of (3.3) on a restricted measure, used below as a hypothesis.
It includes finiteness of the quadratic integrals. -/
def SquareBound (μ : Measure α) (A : α → Op) {t : ℝ} (ht : 0 < t) : Prop :=
  ∀ g : H, MemLp (fun a => resolvent (A a) ht g) 2 μ ∧
    (∫ a, ‖resolvent (A a) ht g‖^2 ∂μ) ≤ (‖g‖ / t)^2

theorem averaged_resolvent (A : α → Op) {t M : ℝ} (ht : 0 < t)
    (hG : SquareBound μ A ht) {v : α → H} (hv : MemLp v 2 μ)
    {f : α → ℂ} (hM : 0 ≤ M) (hf : ∀ᵐ a ∂μ, ‖f a‖ ≤ M)
    (hi : Integrable (fun a => f a • resolvent (A a) ht (v a)) μ) :
    ‖∫ a, f a • resolvent (A a) ht (v a) ∂μ‖ ≤
      M / t * Real.sqrt (∫ a, ‖v a‖^2 ∂μ) := by
  let I := ∫ a, f a • resolvent (A a) ht (v a) ∂μ
  let g := fun a => resolvent (A a) ht I
  obtain ⟨hg,hb⟩ := hG I
  have hs : Real.sqrt (∫ a, ‖g a‖^2 ∂μ) ≤ ‖I‖ / t :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hb⟩
  by_cases hI : I = 0
  · change ‖I‖ ≤ _
    rw [hI,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hI)
  calc
    ‖I‖ * ‖I‖ = ∫ a, ⟪I, f a • resolvent (A a) ht (v a)⟫_ℝ ∂μ := by
      rw [integral_inner hi, ← sq, ← real_inner_self_eq_norm_sq]
    _ ≤ ∫ a, M * (‖g a‖ * ‖v a‖) ∂μ := by
      apply integral_mono_ae (hi.const_inner I)
        ((hg.norm.integrable_mul hv.norm).const_mul M)
      filter_upwards [hf] with a ha
      rw [← map_smul, ← resolvent_symm]
      apply le_trans (le_abs_self _)
      apply le_trans (abs_real_inner_le_norm _ _)
      rw [norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ M * (Real.sqrt (∫ a, ‖g a‖^2 ∂μ) * Real.sqrt (∫ a, ‖v a‖^2 ∂μ)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (holder_norm hg hv) hM
    _ ≤ M * (‖I‖ / t * Real.sqrt (∫ a, ‖v a‖^2 ∂μ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) hM
    _ = _ := by ring

/-- Equation (3.4) from the restricted version of the second bound in (3.3).
The parameter space and measure are arbitrary. -/
theorem eq_3_4 (A : α → Op) {r t M : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hlo : r/2 ≤ t) (hhi : t ≤ r) (hG : SquareBound μ A ht)
    (q : α → H) (hv : MemLp (fun a => resolvent (A a) hr (q a)) 2 μ)
    {f : α → ℂ} (hM : 0 ≤ M) (hf : ∀ᵐ a ∂μ, ‖f a‖ ≤ M)
    (hi : Integrable (fun a => f a • resolvent (A a) ht
      (resolvent (A a) hr (q a))) μ) :
    ‖∫ a, f a • (resolvent (A a) ht (q a) - resolvent (A a) hr (q a)) ∂μ‖ ≤
      (3/2 : ℝ) * r * M * Real.sqrt (∫ a, ‖resolvent (A a) hr (q a)‖^2 ∂μ) := by
  have hd : 0 ≤ r^2 - t^2 := by nlinarith
  have hfrac : (r^2-t^2)/t ≤ (3/2:ℝ)*r := by
    rw [div_le_iff₀ ht]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 2*r+t by positivity)]
  simp_rw [res_diff _ hr ht, smul_comm (f _) (r^2-t^2)]
  rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
  refine (mul_le_mul_of_nonneg_left (averaged_resolvent A ht hG hv hM hf hi) hd).trans ?_
  rw [← mul_assoc, ← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfrac hM) (Real.sqrt_nonneg _)

end Hyponormal.Average
