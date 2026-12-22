module

public import Hyponormal.Criterion
public import Hyponormal.Fredholm

@[expose] public section


/-! Versions of the determinant criterion in the finite projection
definition of the Fredholm determinant, for any fixed Hilbert bases.
The bases need not be countable. The choice of a factor D with DD† = C
is arbitrary, so it also covers the factor on the defect space. -/
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
namespace Hyponormal.Paper
open Frames FormDet
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {T : H →L[ℂ] H} {D : K →L[ℂ] H} {ι κ : Type*}

theorem fredholm (ht : IsHyponormal T) (hc : commutator T = D.comp (adjoint D))
    (e : HilbertBasis ι ℂ H) (hs : Summable (fun i => (⟪e i,commutator T (e i)⟫_ℂ).re))
    (a : ℂ) {r : ℝ} (hr : 0 < r) :
    FredholmLimit (Correction.J (A T a) D hr) (d T D a r) := by
  obtain ⟨L,hL⟩ := (trace_class_iff_summable (commutator_positive ht) e).mpr hs
  rw [hc] at hL
  rw [d_eq T D a hr]
  exact fredholm_limit (J_ge_one _ _ _) (J_bounded _ _ _ (hs_of_trace D hL))

/-- Theorem 2.1 stated directly by summability of the positive trace
and a bound on the limit of ordinary finite matrix determinants. -/
theorem determinant_criterion (ht : T * adjoint T ≤ adjoint T * T)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c)
    (hc : adjoint T * T - T * adjoint T = D.comp (adjoint D))
    (e : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ K)
    (hs : Summable (fun i => (⟪e i,(adjoint T * T - T * adjoint T) (e i)⟫_ℂ).re))
    (Λ : ℝ)
    (hg : ∀ (a : ℂ) (r : ℝ) (hr : 0 < r), r ≤ 1 → ∃ z : ℝ,
      Tendsto (fun s : Finset κ =>
        (compression (Correction.J (A T a) D hr) (basisFrame b s).v).det.re)
        atTop (𝓝 z) ∧ z ≤ 1 + Λ / r^2) :
    ∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧ ∀ S : H →L[ℂ] H, S * T = T * S → ⟪S v,y⟫_ℂ = 0 := by
  have h := (Dictionary.order_bridge T).mpr ht
  obtain ⟨L,hL⟩ := (trace_class_iff_summable (commutator_positive h) e).mpr hs
  refine theorem_2_1 (Λ := Λ) h hns hc hL ?_
  have hD : HSBdd D L := hs_of_trace D (show PositiveTraceBound (D.comp (adjoint D)) L from
    (show commutator T = D.comp (adjoint D) from hc) ▸ hL)
  intro a r hr hr1
  obtain ⟨z,hz,hb⟩ := hg a r hr hr1
  rw [d_eq T D a hr,tendsto_nhds_unique (tendsto_basis b (J_ge_one (A T a) D hr)
    (J_bounded _ _ _ hD)) hz]
  exact hb

end Hyponormal.Paper
