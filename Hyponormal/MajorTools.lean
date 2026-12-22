module

public import Hyponormal.Major

@[expose] public section

open Filter Topology ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace InnerProduct
noncomputable section
namespace Hyponormal.Wave
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable {F : ℂ → (H →L[ℂ] H)} {f : ℂ → ℂ}


omit [CompleteSpace H] in
set_option maxHeartbeats 800000 in
theorem Major.left (h : Major F f) {τ : ℝ} (ht : 0 < τ) (p : ℂ) :
    Integrable (fun z => weight τ p z • F z) Gaussian.area := by
  have hw := weight_integrable ht p
  have hc : Continuous (weight τ p) := by unfold weight; fun_prop
  refine hw.norm.mono' (hc.smul h.cont).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h.bound z))

omit [CompleteSpace H] in
theorem Major.right (h : Major F f) {τ : ℝ} (ht : 0 < τ) (p : ℂ) :
    Integrable (fun z => weight τ p z * f z) Gaussian.area := by
  have hw := weight_integrable ht p
  have hc : Continuous (weight τ p) := by unfold weight; fun_prop
  refine hw.norm.mono' (hc.mul h.scalar).aestronglyMeasurable ?_
  exact ae_of_all _ fun z => (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (h.sbound z))

theorem left_mul_integral (B : Op) (h : ℂ → Op) (hh : Integrable h Gaussian.area) :
    B * (∫ z, h z ∂Gaussian.area) = ∫ z, B * h z ∂Gaussian.area :=
  ((ContinuousLinearMap.mul ℂ Op B).integral_comp_comm hh).symm

end Hyponormal.Wave
