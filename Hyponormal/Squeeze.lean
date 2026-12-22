module

public import Hyponormal.Frames

@[expose] public section


/-! # Tangent bounds and the derivative of a scalar potential -/

noncomputable section
open Filter Topology ContinuousLinearMap
namespace Hyponormal.Frames

/-- Both signs of the difference quotient are handled by taking the minimum
and maximum of the two tangent slopes. -/
theorem slope_squeeze {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : ℝ → ℝ) (r : ℝ → X) (p : ℝ → X →L[ℝ] ℝ) (t : ℝ)
    (hr : DifferentiableAt ℝ r t) (hp : ContinuousAt p t)
    (h : ∀ᶠ s in 𝓝 t, p s (r s - r t) ≤ v s - v t ∧ v s - v t ≤ p t (r s - r t)) :
    HasDerivAt v (p t (deriv r t)) t := by
  have hsl := hasDerivAt_iff_tendsto_slope.mp hr.hasDerivAt
  have hev : Continuous (fun z : (X →L[ℝ] ℝ) × X => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have h₁ : Tendsto (fun s => p s (slope r t s)) (𝓝[≠] t) (𝓝 (p t (deriv r t))) :=
    (hev.tendsto (p t, deriv r t)).comp
      ((hp.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hsl)
  have h₂ : Tendsto (fun s => p t (slope r t s)) (𝓝[≠] t) (𝓝 (p t (deriv r t))) :=
    ((p t).continuous.tendsto _).comp hsl
  have hlo := h₁.min h₂
  have hhi := h₁.max h₂
  rw [min_self] at hlo
  rw [max_self] at hhi
  have he : ∀ᶠ s in 𝓝[≠] t, min (p s (slope r t s)) (p t (slope r t s)) ≤ slope v t s ∧
      slope v t s ≤ max (p s (slope r t s)) (p t (slope r t s)) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    simp only [slope_def_module, map_smul, smul_eq_mul]
    rcases le_total 0 (s - t)⁻¹ with hpos | hneg
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hs.1 hpos),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hs.2 hpos)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hs.2 hneg),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hs.1 hneg)⟩
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (he.mono fun _ h' => h'.1) (he.mono fun _ h' => h'.2))

theorem left_cont {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (τ : (H →L[ℂ] H) →L[ℝ] ℝ) {f : ℝ → (H →L[ℂ] H)} {t : ℝ} (hf : ContinuousAt f t) :
    ContinuousAt (fun s => τ.comp (ContinuousLinearMap.mul ℝ (H →L[ℂ] H) (f s))) t := by
  have h : Continuous (fun X => τ.comp (ContinuousLinearMap.mul ℝ (H →L[ℂ] H) X)) :=
    continuous_const.clm_comp (ContinuousLinearMap.mul ℝ (H →L[ℂ] H)).continuous
  exact h.continuousAt.comp hf

end Hyponormal.Frames
