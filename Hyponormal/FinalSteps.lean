module

public import Hyponormal.RationalBounds
public import Hyponormal.SchurLink
public import Hyponormal.ReflectionJ
public import Hyponormal.RieszMeasure
public import Hyponormal.HeatSquare

@[expose] public section


/-! Final dependency audit, second pass.
The structure Remaining lists the three inputs to this reduction.
Hyponormal.all_inputs in Targets.lean supplies them in the nonnormal transitive case. -/

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Hyponormal.Reduction
open Cutoff Selection.Stopping Plane FormDet

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : H →L[ℂ] H} {D : F →L[ℂ] H} {e : F}

/-- The distributional Laplacian of the concrete potential is a measure.
Use the ordinary product coordinates when differentiating. -/
def PositiveMeasure (T : H →L[ℂ] H) (ξ : H) : Prop :=
  ∃ μ : Measure (ℂ × ℂ), IsLocallyFiniteMeasure μ ∧
    ∀ φ : ℂ × ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = -(∫ x, AcrossPlane.U T ξ x * AcrossPlane.lap φ x)

theorem potential_measure (hc : commutator T = D.comp (adjoint D)) (he : ‖e‖ = 1) :
    PositiveMeasure T (D e) :=
  AcrossPlane.riesz_measure T D e hc he

theorem has_column (h0 : commutator T ≠ 0)
    (hc : commutator T = D.comp (adjoint D)) : ∃ e, ‖e‖ = 1 ∧ D e ≠ 0 := by
  have hx : ∃ x, D x ≠ 0 := by
    by_contra! h
    apply h0
    rw [hc]
    ext y
    exact h _
  obtain ⟨x,hx⟩ := hx
  have hn : x ≠ 0 := fun h => hx (by rw [h,map_zero])
  let c := ((‖x‖ : ℂ)⁻¹)
  have hc' : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn))
  refine ⟨c • x,?_,?_⟩
  · rw [norm_smul,show ‖c‖ = ‖x‖⁻¹ by
      unfold c
      rw [norm_inv,Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)],
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  · rw [map_smul]
    exact smul_ne_zero hc' hx

/-- These are three mathematical problems, not three ambient axioms.
The last is a geometric existence statement for all sufficiently
regular data, including the stopped, measurable partitions. -/
structure Remaining (T : H →L[ℂ] H) : Prop where
  planar : PlanarBound T
  local_formula : ∀ ξ : H, ξ ≠ 0 → PositiveMeasure T ξ → OneBall T ξ
  squares : ∀ ξ : H, ξ ≠ 0 → Squares T ξ

theorem remaining_of_heat (heat : HeatSquare.HeatBound T)
    (potential : ∀ ξ : H, ξ ≠ 0 → PositiveMeasure T ξ → OneBall T ξ)
    (geometry : ∀ ξ : H, ξ ≠ 0 → Squares T ξ) : Remaining T :=
  ⟨fun n => (HeatSquare.planar T (rad_pos n) heat).1, potential, geometry⟩

/-- This is the full route from a comparison at two radii to the
conclusion, subject to the three remaining obligations. -/
theorem pair_from_two_radii (ht : IsHyponormal T) (h0 : commutator T ≠ 0)
    (hc : commutator T = D.comp (adjoint D)) {L : ℝ} (hd : HSBdd D L)
    (h2 : TwoRadii T D) (pending : Transitive T → Remaining T) :
    PairExists T := by
  by_contra h
  have htr := transitive_of_no_pair h
  have ho := pending htr
  obtain ⟨e,he,hne⟩ := has_column h0 hc
  have hF := ho.local_formula _ hne (potential_measure hc he)
  obtain ⟨E,N,hE,hsub,hpos,hs⟩ := common_centres ht h0 htr hne ho.planar hF
  have hK : SchurLink.KComparison T D e E N :=
    fun a _ i _ j hij => (schur_data hd he h2 a i j hij).2
  obtain ⟨cmp,⟨dual⟩⟩ := SchurLink.proposition_6_1 T D e E N hc he hE hs hK
  obtain ⟨grid⟩ := ho.squares _ hne E N hE hsub hpos hs
  exact h ((orthogonal_pair_iff_hyperinvariant T).mpr
    (LocalTree.from_cells hc ho.planar he hE (by simpa only [Slow,neg_div] using hs)
      cmp dual grid))

/-- Conditional version of Theorem 2.1 using the finite-section determinant.
General rank additionally needs harmonicity of its logarithm. -/
theorem criterion (ht : IsHyponormal T)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c)
    (hc : commutator T = D.comp (adjoint D))
    {L Λ : ℝ} (hd : HSBdd D L) (hg : Growth T D Λ) (hp : HarmonicLog T D)
    (pending : Transitive T → Remaining T) : PairExists T := by
  by_cases h0 : commutator T = 0
  · exact pair_of_commutator_zero h0 hns
  exact pair_from_two_radii ht h0 hc hd
    (fun a _ _ hr _ hle => FormDet.two_radii_of_pde T D hd hg hp a hr hle) pending

/-- The rational branch does not require HarmonicLog or the Fredholm
determinant. Both bounds follow from the finite compression argument. -/
theorem rational_pair (hi : ¬ FiniteDimensional ℂ H)
    (ht : IsHyponormal T) (hc : RationallyCyclic T)
    (pending : commutator T ≠ 0 → Transitive T → Remaining T) :
    PairExists T := by
  by_cases h0 : commutator T = 0
  · exact normal_rational_pair hi hc h0
  obtain ⟨D,hD,_⟩ := commutator_factor ht
  have hf : commutator T = D.comp (adjoint D) := hD
  obtain ⟨hb,_,h2⟩ := lemma_2_2 ht hc hf
  exact pair_from_two_radii ht h0 hf hb h2 (pending h0)

theorem rank_one_pair (ht : IsHyponormal T) (hr : RankOne T)
    (pending : Transitive T → Remaining T) : PairExists T := by
  by_contra h
  have htr := transitive_of_no_pair h
  have ho := pending htr
  exact h (rank_one ht hr ho.planar (fun _ C hC hc =>
    ⟨ho.local_formula _ hC (potential_measure hc norm_one),ho.squares _ hC⟩))

theorem strong_conditional
    (pending : ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, IsHyponormal T →
      RationallyCyclic T ∨ RankOne T → commutator T ≠ 0 → Transitive T → Remaining T) :
    StrongClaim H := by
  intro hi T ht hc
  have h := pending hi T ht hc
  rcases hc with hr|hr
  · exact rational_pair hi ht hr h
  · exact rank_one_pair ht hr (h hr.ne_zero)

theorem main_conditional
    (pending : ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, IsHyponormal T →
      RationallyCyclic T → commutator T ≠ 0 → Transitive T → Remaining T) :
    MainClaim H := by
  intro hi T ht
  have : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with hs | hn
    · exfalso
      apply hi
      refine ⟨⟨∅,?_⟩⟩
      apply Submodule.eq_top_iff'.mpr
      intro x
      rw [Subsingleton.elim x (0 : H)]
      exact Submodule.zero_mem _
    · exact hn
  exact main_of_rational_case T (fun hc => rational_pair hi ht hc (pending hi T ht hc))
end Hyponormal.Reduction
