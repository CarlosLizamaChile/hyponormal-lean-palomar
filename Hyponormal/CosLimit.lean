module

public import Hyponormal.Wave
public import Hyponormal.HeatProduct

@[expose] public section


/-! # Convergence of the discrete wave product to the heat semigroup

The exact centered second difference is a product of two first
differences. This avoids a second-order Taylor remainder estimate.
-/

noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.Wave
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable (B : H →L[ℂ] H)


lemma exp_slope (X : Op) :
    Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • X) - 1))
      (𝓝[≠] 0) (𝓝 X) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp_smul_const' X (0:ℝ))
  simpa only [zero_add,zero_smul,NormedSpace.exp_zero,mul_one] using h

lemma centered (t : ℝ) :
    wave B t - 1 = ((-2:ℝ)⁻¹) •
      ((NormedSpace.exp (t • (Complex.I • B)) - 1) *
       (NormedSpace.exp (t • (-(Complex.I • B))) - 1)) := by
  let X := t • (Complex.I • B)
  let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
  have hmul : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]
  have heq : wave B t =
      ((2:ℝ)⁻¹) • (NormedSpace.exp X + NormedSpace.exp (-X)) := by
    unfold wave X
    rw [mul_smul, Complex.coe_smul, neg_smul, mul_smul, Complex.coe_smul,
      ← Complex.coe_smul ((2:ℝ)⁻¹), Complex.ofReal_inv,Complex.ofReal_ofNat]
  rw [heq,smul_neg]
  change ((2:ℝ)⁻¹) • (NormedSpace.exp X + NormedSpace.exp (-X)) - 1 =
    _ • ((NormedSpace.exp X - 1) * (NormedSpace.exp (-X) - 1))
  rw [sub_mul,mul_sub,hmul,mul_one,one_mul, inv_neg]
  module

def heatStep (v : ℝ) (n : ℕ) : ℝ := v / ((n:ℝ)+1)
def waveStep (v : ℝ) (n : ℕ) : ℝ := Real.sqrt (2 * heatStep v n)

variable (v : ℝ) (hv : 0 < v)

include hv in
lemma heat_step_pos (n : ℕ) : 0 < heatStep v n := by
  unfold heatStep
  positivity

include hv in
lemma heat_step_zero : Tendsto (heatStep v) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨tendsto_const_nhds.div_atTop ?_,
    Eventually.of_forall (fun n => (heat_step_pos v hv n).ne')⟩
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

include hv in
lemma wave_step_zero : Tendsto (waveStep v) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  have h := ((tendsto_nhdsWithin_iff.mp (heat_step_zero v hv)).1.const_mul 2).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  exact ⟨h,Eventually.of_forall fun n =>
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (heat_step_pos v hv n))).ne'⟩

include hv in
lemma wave_slope :
    Tendsto (fun n => (heatStep v n)⁻¹ • (wave B (waveStep v n) - 1))
      atTop (𝓝 (-(B * B))) := by
  have h := (((exp_slope (Complex.I • B)).comp (wave_step_zero v hv)).mul
    ((exp_slope (-(Complex.I • B))).comp (wave_step_zero v hv))).neg
  rw [mul_neg,neg_neg,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,
    neg_one_smul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [centered,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,← neg_smul]
  have hs : waveStep v n ^ 2 = 2 * heatStep v n :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (heat_step_pos v hv n).le)
  rw [←sq,inv_pow,hs,mul_inv_rev,inv_neg,mul_neg]

include hv in
lemma step_diff :
    Tendsto (fun n => (heatStep v n)⁻¹ •
      (wave B (waveStep v n) - NormedSpace.exp (heatStep v n • (-(B * B)))))
      atTop (𝓝 0) := by
  have h := (wave_slope B v hv).sub ((exp_slope (-(B * B))).comp (heat_step_zero v hv))
  rw [sub_self] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  rw [←smul_sub,sub_sub_sub_cancel_right]


lemma full_heat (n : ℕ) :
    NormedSpace.exp (heatStep v n • (-(B * B))) ^ (n+1) =
    NormedSpace.exp (v • (-(B * B))) := by
  let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    Nat.cast_succ,heatStep,mul_div_cancel₀ _ (by positivity)]

include hv in
omit [CompleteSpace H] in
lemma full_error (n : ℕ) (X : Op) :
    v * ‖(heatStep v n)⁻¹ • X‖ = ↑(n+1) * ‖X‖ := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (heat_step_pos v hv n).le),
    ← mul_assoc,heatStep,inv_div,Nat.cast_succ]
  congr 1
  field_simp

/-- Operator-norm convergence of the cosine approximants for a bounded
self-adjoint operator on an arbitrary complex Hilbert space. -/
theorem cos_limit (hB : B† = B) (v : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => (wave B (Real.sqrt (2*v / ((n:ℝ)+1))))^(n+1))
      atTop (𝓝 (NormedSpace.exp (v • (-(B * B))))) := by
  have h := (step_diff B v hv).norm.const_mul v
  rw [norm_zero,mul_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  have hc := HeatProduct.semigroup_bound B (heatStep v n) (heat_step_pos v hv n).le
  rw [HeatSquare.semigroup,hB] at hc
  have hw : Real.sqrt (2*v / ((n:ℝ)+1)) = waveStep v n := by
    rw [waveStep,heatStep,mul_div_assoc]
  rw [full_error v hv, hw, ← full_heat B v n]
  exact HeatProduct.telescope (norm_wave_le hB _) hc _

end Hyponormal.Wave
