module

public import Hyponormal.FinalSteps
public import Hyponormal.ApproxIdentity
public import Hyponormal.Transport
public import Hyponormal.Remainder
public import Hyponormal.KernelLimit

@[expose] public section


open Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Hyponormal.Riesz
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {T : H →L[ℂ] H} {D : K →L[ℂ] H} {e : K} {ξ : H}

/-! A local Newton representation obtained from the distributional
Laplacian. The remainder is continuous. No harmonic regularity of that
remainder and no mean value formula for it are needed. -/

lemma localize {μ : Measure P} {x o : P} {R s : ℝ}
    (hx : x ∈ closedBall o (R+1)) (hs : s ≤ 1) :
    (∫ y in closedBall o (R+2), F s (q x y) - F 1 (q x y) ∂μ) =
      (∫ y, F s (q x y) - F 1 (q x y) ∂μ) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have h : y ∉ closedBall x 1 := by
    intro h
    apply hy
    rw [mem_closedBall] at *
    linarith [dist_triangle y x o]
  simp [F,not_le.mpr (hs.trans_lt (outside_unit h)),not_le.mpr (outside_unit h)]

theorem of_measure (hpos : Reduction.PositiveMeasure T ξ) :
    Plane.RieszProperty T ξ := by
  obtain ⟨μ,hfin,hμ⟩ := hpos
  have : IsLocallyFiniteMeasure μ := hfin
  let u := AcrossPlane.U T ξ
  have hu := AcrossPlane.U_locally_integrable T ξ
  obtain ⟨C,hC,hl⟩ := ApproxIdentity.approximate
  intro q₀ R _
  let B := closedBall ((q₀,0) : P) (R+2)
  let ν := μ.restrict B
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  apply transport T ξ hC ν _ (continuous_remainder ν hu).continuousOn
  intro x hx hne
  let g := ∫ y, u y * G 1 (q x y)
  have ht : Tendsto (fun s => ∫ y, F s (q x y) - F 1 (q x y) ∂ν)
      (𝓝[>] 0) (𝓝 (C * u x - g)) := by
    refine ((hl x u hu (AcrossPlane.continuousAt_U T ξ (norm_pos_iff.mpr hne))).sub_const g).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
      with s hs hs1
    exact ((localize (μ := μ) hx (le_of_lt hs1)).trans (test_identity hu hμ x hs (le_of_lt hs1))).symm
  have hfinal := (kernel_difference_limit x ht).2
  change C * u x = (g - ∫ y, F 1 (q x y) ∂ν) + ∫ y, 1 / q x y ∂ν
  rw [hfinal]
  ring

theorem local_formula (hc : commutator T = D.comp (adjoint D)) (he : ‖e‖ = 1) :
    Plane.RieszProperty T (D e) :=
  of_measure (Reduction.potential_measure hc he)

theorem one_ball (hξ : ξ ≠ 0) (hpos : Reduction.PositiveMeasure T ξ) :
    Reduction.OneBall T ξ := by
  have : Nontrivial H := ⟨ξ,0,hξ⟩
  obtain ⟨a,ha⟩ := spectrum.nonempty T
  exact ⟨a,ha,1,zero_lt_one,of_measure hpos a 1 zero_lt_one⟩

open Plane in
/-- Lemma 5.1, for the actual column of the factorization. -/
theorem increments (hc : commutator T = D.comp (adjoint D)) (he : ‖e‖ = 1) :
    ∃ θ : ℂ → ℝ, (∀ a, 0 ≤ θ a) ∧ LocallyIntegrable θ Gaussian.area ∧
      (∀ᵐ a ∂Gaussian.area, Tendsto (fun r => radial T (D e) a (r/2) - radial T (D e) a r)
        (𝓝[>] 0) (𝓝 (θ a * Real.log 4))) ∧
      ∀ (a : ℂ) (R c : ℝ), 0 < c →
        (∀ᵐ z ∂Gaussian.area.restrict (ball a R), c ≤ θ z) →
        ∀ S : Set ℂ, IsCompact S → S ⊆ ball a R →
        ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ S,
          c * Real.log (1 / r^2) - C ≤ radial T (D e) z r :=
  lemma_5_1 (local_formula hc he)

end Hyponormal.Riesz
