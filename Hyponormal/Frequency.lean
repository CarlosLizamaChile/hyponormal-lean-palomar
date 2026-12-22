module

public import Hyponormal.HeatSquare

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Hyponormal.Wave

def weight (τ : ℝ) (p : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (((-τ * ‖z‖^2 : ℝ) : ℂ) +
    (((p.re*z.re + p.im*z.im : ℝ) : ℂ)*Complex.I))

open scoped InnerProductSpace

lemma weight_norm (τ : ℝ) (p z : ℂ) : ‖weight τ p z‖ = Real.exp (-τ * ‖z‖^2) := by
  rw [weight,Complex.norm_exp,Complex.add_re,Complex.ofReal_re]
  simp

lemma weight_integrable {τ : ℝ} (hτ : 0 < τ) (p : ℂ) :
    Integrable (weight τ p) Gaussian.area := by
  apply (Gaussian.area_weight hτ).mono'
  · exact (show Continuous (weight τ p) by unfold weight; fun_prop).aestronglyMeasurable
  exact Eventually.of_forall fun z => (weight_norm τ p z).le

lemma mass {τ : ℝ} (hτ : 0 < τ) :
    (∫ z : ℂ, Real.exp (-τ * ‖z‖^2) ∂Gaussian.area) = 1/τ := by
  rw [Gaussian.area,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    GaussianFourier.integral_rexp_neg_mul_sq_norm hτ,Complex.finrank_real_complex,smul_eq_mul]
  norm_num
  field_simp [Real.pi_ne_zero]

lemma weight_fourier {τ : ℝ} (hτ : 0 < τ) (p : ℂ) :
    (∫ z, weight τ p z ∂Gaussian.area) =
      ((1/τ * Real.exp (-(‖p‖^2)/(4*τ)) : ℝ) : ℂ) := by
  have hf := Gaussian.planar_fourier hτ (-p)
  rw [norm_neg] at hf
  rw [Gaussian.area,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one]
  refine Eq.trans ?_ hf
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [weight,inner_neg_left,Complex.ofReal_neg,neg_mul_neg]
  have hd : ⟪p,z⟫_ℝ = p.re*z.re+p.im*z.im := by
    change (z * star p).re = _
    simp [Complex.mul_re]
    ring
  rw [hd]
  push_cast
  ring_nf

lemma weight_re {τ : ℝ} (hτ : 0 < τ) (p : ℂ) :
    0 ≤ (∫ z, weight τ p z ∂Gaussian.area).re := by
  rw [weight_fourier hτ,Complex.ofReal_re]
  positivity

lemma weight_im {τ : ℝ} (hτ : 0 < τ) (p : ℂ) :
    (∫ z, weight τ p z ∂Gaussian.area).im = 0 := by
  rw [weight_fourier hτ,Complex.ofReal_im]

end Hyponormal.Wave
