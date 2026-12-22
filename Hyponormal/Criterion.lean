module

public import Hyponormal.Harmonic
public import Hyponormal.Paper
public import Hyponormal.TraceBound

@[expose] public section


/-! General determinant criterion, without a harmonicity hypothesis. -/
noncomputable section
open Filter Topology MeasureTheory Metric Set ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
namespace Hyponormal.Paper
open FormDet Frames Plane Selection.Stopping

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {T : H →L[ℂ] H} {D : K →L[ℂ] H} {e : K} {L Λ : ℝ}

theorem two_radii (hc : commutator T = D.comp (adjoint D)) (hd : HSBdd D L)
    (hg : Growth T D Λ) : Reduction.TwoRadii T D :=
  fun a _ _ hr _ hle => two_radii_of_pde T D hd hg (harmonic_log hd hc) a hr hle

theorem theorem_2_1 (ht : IsHyponormal T)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c)
    (hc : commutator T = D.comp (adjoint D))
    (htrace : PositiveTraceBound (commutator T) L) (hg : Growth T D Λ) :
    ∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧ ∀ S : H →L[ℂ] H, S * T = T * S → ⟪S v,y⟫_ℂ = 0 := by
  rw [hc] at htrace
  have hd : HSBdd D L := hs_of_trace D htrace
  exact criterion_of_two_radii ht hns hc hd (two_radii hc hd hg)

theorem lemma_2_2 (ht : IsHyponormal T) (hr : RationallyCyclic T)
    (hc : commutator T = D.comp (adjoint D)) :
    PositiveTraceBound (commutator T) (‖T‖^2) ∧
      (∀ a r, 0 < r → 1 ≤ d T D a r ∧ d T D a r ≤ 1 + ‖T‖^2/r^2) ∧
      ∀ a r R, 0 < r → r ≤ R → r^2 * d T D a r ≤ R^2 * d T D a R := by
  obtain ⟨hb,hd,h2⟩ := Reduction.lemma_2_2 ht hr hc
  refine ⟨?_,fun a r hr => ?_,fun a r R hr hle => ?_⟩
  · rw [hc]
    exact (trace_iff_hs D).mpr hb
  · rw [d_eq T D a hr]
    exact hd a r hr
  · rw [d_eq T D a hr,d_eq T D a (hr.trans_le hle)]
    exact h2 a _ _ _ _ hle

theorem proposition_3_3 (ht : IsHyponormal T) (htr : Transitive T)
    (h0 : commutator T ≠ 0) {ξ : H} (hξ : ξ ≠ 0)
    {p q : ℂ} {R : ℝ} (hq : q ∈ spectrum ℂ T) (hq' : q ∈ ball p R) :
    ¬ Summable (fun n => Real.sqrt (∫ a in ball p R,
      Correction.err (A T a) (rad_pos n) ξ ^ 2 ∂Gaussian.area)) :=
  Cutoff.proposition_3_3 ht htr (Reduction.shift_ne h0) hξ (Wave.planar_bound ht) hq hq'

theorem corollary_5_2 (ht : IsHyponormal T) (h0 : commutator T ≠ 0)
    (htr : Transitive T) (hc : commutator T = D.comp (adjoint D))
    (he : ‖e‖ = 1) (hξ : D e ≠ 0) (hd : HSBdd D L) (hg : Growth T D Λ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E N, IsCompact E ∧ E ⊆ spectrum ℂ T ∧ 0 < Gaussian.area E ∧
      Slow T (D e) E N ε ∧ ∀ a ∈ E, ∀ n ≥ N,
      0 ≤ dyadicK T D e (n+1) a - dyadicK T D e n a ∧
      dyadicK T D e (n+1) a - dyadicK T D e n a ≤ ε :=
  Hyponormal.corollary_5_2 ht h0 htr hc he hξ hd (two_radii hc hd hg) hε

end Hyponormal.Paper
