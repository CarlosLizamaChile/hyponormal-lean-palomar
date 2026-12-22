module

public import Hyponormal.MajorTools
public import Hyponormal.ScalarLimit
public import Hyponormal.Wave

@[expose] public section

open Filter Topology ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace InnerProduct
noncomputable section
namespace Hyponormal.Wave
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable {F : ℂ → (H →L[ℂ] H)} {f : ℂ → ℂ}


private lemma weight_plus (τ t : ℝ) (p r z : ℂ) :
    weight τ p z * Complex.exp (((t:ℂ)*Complex.I)*(coord r z:ℂ)) =
      weight τ (p + t • r) z := by
  unfold weight coord
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

private lemma weight_minus (τ t : ℝ) (p r z : ℂ) :
    weight τ p z * Complex.exp (-((t:ℂ)*Complex.I)*(coord r z:ℂ)) =
      weight τ (p - t • r) z := by
  simpa only [Complex.ofReal_neg, neg_mul, neg_smul, sub_eq_add_neg] using
    weight_plus τ (-t) p r z

private lemma scalar_pt (τ t : ℝ) (p r z : ℂ) (f : ℂ → ℂ) :
    weight τ p z * (halfSum (coord r z) t * f z) =
      ((2:ℂ)⁻¹) * (weight τ (p - t • r) z * f z + weight τ (p + t • r) z * f z) := by
  rw [← weight_minus, ← weight_plus, halfSum]
  ring

private lemma half_re (a b : ℂ) :
    (((2:ℂ)⁻¹)*(a+b)).re = (2:ℝ)⁻¹ * (a.re+b.re) := by
  rw [show ((2:ℂ)⁻¹) = (((2:ℝ)⁻¹:ℝ):ℂ) by simp, Complex.re_ofReal_mul, Complex.add_re]

private lemma op_pt (τ t : ℝ) (p r z : ℂ) (B : Op) (F : ℂ → Op) :
    weight τ p z • (wave (B - (coord r z : ℂ) • 1) t * F z) =
      ((2:ℂ)⁻¹) • (NormedSpace.exp (((t:ℂ)*Complex.I) • B) *
        (weight τ (p - t • r) z • F z) +
        NormedSpace.exp ((-((t:ℂ)*Complex.I)) • B) *
        (weight τ (p + t • r) z • F z)) := by
  simp only [shift, smul_mul_assoc, add_mul, mul_smul_comm]
  rw [smul_comm (weight τ p z) ((2:ℂ)⁻¹), smul_add, smul_smul, smul_smul,
    weight_minus, weight_plus]

/-- Multiplying on the left by a shifted wave averages the two translated
frequencies. The two constant operator multipliers have norm at most one. -/
theorem wave_step (hm : Major F f) (B : Op) (hB : adjoint B = B) (r : ℂ) (t : ℝ) :
    Major (fun z => wave (B - (coord r z : ℂ) • 1) t * F z)
      (fun z => halfSum (coord r z) t * f z) := by
  have hr : Continuous (coord r) := by unfold coord; fun_prop
  refine ⟨((continuous_shift B t).comp hr).mul hm.cont,
    ((halfSum_continuous t).comp hr).mul hm.scalar, ?_, ?_, ?_⟩
  · intro z
    have hb : adjoint (B - (coord r z : ℂ) • 1) = B - (coord r z : ℂ) • 1 := by
      rw [← star_eq_adjoint, star_sub, star_smul, star_one, star_eq_adjoint, hB,
        Complex.star_def, Complex.conj_ofReal]
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_wave_le hb t) (hm.bound z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  · intro z
    exact (norm_mul_le _ _).trans ((mul_le_mul (halfSum_bound _ _) (hm.sbound z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  · intro τ ht p
    have hterm (X : Op) (hn : ‖X‖ ≤ 1) (q : ℂ) :
        ‖X * (∫ z, weight τ q z • F z ∂Gaussian.area)‖ ≤
          (∫ z, weight τ q z * f z ∂Gaussian.area).re :=
      (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (hm.dom ht q))
    have hneg := norm_exp_le hB (-t)
    rw [Complex.ofReal_neg, neg_mul] at hneg
    simp_rw [op_pt, scalar_pt]
    rw [integral_smul, integral_const_mul,
      integral_add ((hm.left ht (p - t • r)).const_mul _) ((hm.left ht (p + t • r)).const_mul _),
      integral_add (hm.right ht _) (hm.right ht _),
      ← left_mul_integral _ _ (hm.left ht (p - t • r)),
      ← left_mul_integral _ _ (hm.left ht (p + t • r)),
      half_re, norm_smul, norm_inv, Complex.norm_two]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (hterm _ (norm_exp_le hB t) _) (hterm _ hneg _))) (by norm_num)

end Hyponormal.Wave
