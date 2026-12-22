module

public import Hyponormal.BasisCriterion
public import Hyponormal.Canonical
public import Hyponormal.Domain

@[expose] public section


/-! The same criterion with the canonical defect space of §2.
No external determinant, trace functional, harmonicity, compact set,
geometric tree or selection is assumed in these statements. -/
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
namespace Hyponormal.Article
open Frames FormDet Correction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {Λ : ℝ}

abbrev defect (T : H →L[ℂ] H) := Canonical.D (commutator T)
def traceClass (T : H →L[ℂ] H) : Prop := ∃ L, PositiveTraceBound (commutator T) L
def Δ (T : H →L[ℂ] H) (a : ℂ) (r : ℝ) := d T (defect T) a r

theorem factor (ht : IsHyponormal T) :
    commutator T = (defect T).comp (adjoint (defect T)) :=
  Canonical.factor (commutator_positive ht)

theorem hs (ht : IsHyponormal T) (htc : traceClass T) : ∃ L, HSBdd (defect T) L := by
  obtain ⟨L,hL⟩ := htc
  rw [factor ht] at hL
  exact ⟨L,hs_of_trace _ hL⟩

theorem determinant (ht : IsHyponormal T) (htc : traceClass T)
    (a : ℂ) {r : ℝ} (hr : 0 < r) :
    let M := J (A T a) (defect T) hr
    (∃ L, PositiveTraceBound (M - 1) L) ∧ FredholmLimit M (Δ T a r) := by
  obtain ⟨L,hL⟩ := hs ht htc
  have h1 := J_ge_one (A T a) (defect T) hr
  have h2 := J_bounded (A T a) (defect T) hr hL
  dsimp only
  rw [Δ, d_eq T _ a hr]
  exact ⟨(bounded_iff_trace h1).mp h2,fredholm_limit h1 h2⟩

/-- Theorem 2.1, with the factor and determinant fixed, even for arbitrary rank. -/
theorem theorem_2_1 (ht : T * adjoint T ≤ adjoint T * T)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c)
    (htc : traceClass T)
    (hg : ∀ a r, 0 < r → r ≤ 1 → Δ T a r ≤ 1 + Λ/r^2) :
    ∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧ ∀ S : H →L[ℂ] H, S * T = T * S → ⟪S v,y⟫_ℂ = 0 := by
  have h := (Dictionary.order_bridge T).mpr ht
  obtain ⟨L,hL⟩ := htc
  exact Paper.theorem_2_1 (Λ := Λ) h hns (factor h) hL hg

theorem lemma_2_2 (ht : IsHyponormal T) (hr : RationallyCyclic T) :
    traceClass T ∧ (∀ a r, 0 < r → 1 ≤ Δ T a r ∧ Δ T a r ≤ 1 + ‖T‖^2/r^2) ∧
    ∀ a r R, 0 < r → r ≤ R → r^2 * Δ T a r ≤ R^2 * Δ T a R := by
  obtain ⟨h,h'⟩ := Paper.lemma_2_2 ht hr (factor ht)
  exact ⟨⟨_,h⟩,h'⟩

theorem log_harmonic (ht : IsHyponormal T) (htc : traceClass T) :
    HarmonicLog T (defect T) := by
  obtain ⟨L,hL⟩ := hs ht htc
  exact harmonic_log hL (factor ht)

theorem lemma_4_2 (ht : IsHyponormal T) (htc : traceClass T)
    (hg : ∀ a r, 0 < r → r ≤ 1 → Δ T a r ≤ 1 + Λ/r^2)
    {e : Canonical.space (commutator T)} (he : ‖e‖ = 1)
    (a : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hle : r ≤ R) :
    let P := A T a
    let D := defect T
    r^2 * Δ T a r ≤ R^2 * Δ T a R ∧
    (0 ≤ k (J P D hr) e - k (J P D hR) e ∧
      k (J P D hr) e - k (J P D hR) e ≤ Real.log (b P hR (D e) / b P hr (D e))) ∧
    ∀ x, K (J P D hR) e x ≤ K (J P D hr) e x ∧
      K (J P D hr) e x ≤ (b P hR (D e) / b P hr (D e)) * K (J P D hR) e x := by
  obtain ⟨L,hL⟩ := hs ht htc
  have growth : Growth T (defect T) Λ := hg
  refine ⟨?_,reflection T (defect T) hL growth (log_harmonic ht htc) he a hr hR hle⟩
  rw [Δ, Δ, d_eq T _ a hr, d_eq T _ a hR]
  exact Paper.two_radii (factor ht) hL growth a r R hr hR hle

end Hyponormal.Article
