module

public import Hyponormal.Local

@[expose] public section

open scoped InnerProductSpace ComplexConjugate NNReal
open Set Metric ContinuousLinearMap
noncomputable section
namespace Hyponormal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

open Filter Topology

/-! Analytic core of Proposition 3.3, with an arbitrary Banach space of test
functions. M is multiplication by the coordinate, L is integration. -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def cutKernel (M : F →L[ℂ] F) (f : F) (w : ℂ) : F :=
  Ring.inverse (w • (1 : F →L[ℂ] F) - M) f

omit [CompleteSpace F] in
theorem cutKernel_eq (M : F →L[ℂ] F) (f : F) (w : ℂ)
    (hu : IsUnit (w • (1 : F →L[ℂ] F) - M)) :
    w • cutKernel M f w - M (cutKernel M f w) = f := by
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) f
  exact h

theorem cutKernel_diff (M : F →L[ℂ] F) (f : F) {U : Set ℂ}
    (hu : ∀ w ∈ U, IsUnit (w • (1 : F →L[ℂ] F) - M)) :
    DifferentiableOn ℂ (cutKernel M f) U := by
  intro w hw
  have hd : DifferentiableAt ℂ (fun z : ℂ => z • (1 : F →L[ℂ] F) - M) w :=
    (differentiableAt_id.smul_const _).sub_const _
  exact ((hd.inverse (hu w hw)).clm_apply (differentiableAt_const f)).differentiableWithinAt

omit [CompleteSpace F] in
theorem dyadic_operator_limit (U : ℕ → F →L[ℂ] H) {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n) (hs : Summable d)
    (h : ∀ n f, ‖U (n+1) f - U n f‖ ≤ 3/2 * d n * ‖f‖) :
    ∃ B : F →L[ℂ] H, Tendsto U atTop (𝓝 B) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  apply Summable.of_nonneg_of_le (fun _ => dist_nonneg) _ (hs.mul_left (3/2:ℝ))
  intro n
  rw [dist_comm, dist_eq_norm]
  exact opNorm_le_bound _ (mul_nonneg (by norm_num) (hd n)) (h n)

theorem constant_on_test_disk {T : Op} (ht : IsHyponormal T) (htr : Transitive T)
    (M : F →L[ℂ] F) (L : F →L[ℂ] ℂ) (f : F) (B : F →L[ℂ] H) (x : H)
    (hB : ∀ g : F, B (M g) - T (B g) = (L g) • x)
    {z : ℂ} (hz : z ∈ spectrum ℂ T) (hn : A T z ≠ 0) {r : ℝ} (hr : 0 < r)
    (hu : ∀ w ∈ closedBall z r, IsUnit (w • (1 : F →L[ℂ] F) - M))
    {c : ℂ} (hc : ∀ w ∈ closedBall z r, L (cutKernel M f w) = c) :
    B f + c • x = 0 := by
  apply local_equation ht htr hz hn hr
    (B.differentiable.comp_differentiableOn (cutKernel_diff M f hu))
  intro w hw
  rw [Function.comp_apply, A_apply]
  have h := congrArg B (cutKernel_eq M f w (hu w hw))
  rw [map_sub, map_smul] at h
  rw [← h, ← hc w hw, ← hB]
  abel

/-- With the estimates of (3.4), convergence of the residual in weak
integrals, and the two scalar cutoff identities, summability is impossible. -/
theorem divergence_from_tests {T : Op} (ht : IsHyponormal T) (htr : Transitive T)
    {x : H} (hx : x ≠ 0) (M : F →L[ℂ] F) (L : F →L[ℂ] ℂ) (f : F)
    (U : ℕ → F →L[ℂ] H) {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n)
    (hstep : ∀ n g, ‖U (n+1) g - U n g‖ ≤ 3/2 * d n * ‖g‖)
    (hweak : ∀ g : F, Tendsto (fun n => U n (M g) - T (U n g)) atTop (𝓝 (L g • x)))
    {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ spectrum ℂ T) (hz₁ : z₁ ∈ spectrum ℂ T)
    (hn₀ : A T z₀ ≠ 0) (hn₁ : A T z₁ ≠ 0) {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hu₀ : ∀ w ∈ closedBall z₀ r₀, IsUnit (w • (1 : F →L[ℂ] F) - M))
    (hu₁ : ∀ w ∈ closedBall z₁ r₁, IsUnit (w • (1 : F →L[ℂ] F) - M))
    (hc₀ : ∀ w ∈ closedBall z₀ r₀, L (cutKernel M f w) = 0)
    (hc₁ : ∀ w ∈ closedBall z₁ r₁, L (cutKernel M f w) = -1) :
    ¬ Summable d := by
  intro hs
  obtain ⟨B,hB⟩ := dyadic_operator_limit U hd hs hstep
  have hev (g : F) : Tendsto (fun n => U n g) atTop (𝓝 (B g)) :=
    ((ContinuousLinearMap.apply ℂ H g).continuous.tendsto B).comp hB
  have he (g : F) : B (M g) - T (B g) = L g • x :=
    tendsto_nhds_unique ((hev (M g)).sub ((T.continuous.tendsto _).comp (hev g))) (hweak g)
  have h₀ := constant_on_test_disk ht htr M L f B x he hz₀ hn₀ hr₀ hu₀ hc₀
  have h₁ := constant_on_test_disk ht htr M L f B x he hz₁ hn₁ hr₁ hu₁ hc₁
  simp only [zero_smul, add_zero] at h₀
  exact hx (by simpa [h₀] using h₁)

end Hyponormal
