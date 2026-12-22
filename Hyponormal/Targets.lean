module

public import Hyponormal.Squares
public import Hyponormal.Decomposition
public import Hyponormal.HeatBound

@[expose] public section


/-! Closed proofs of Theorems 1.1 and 1.2.  The additional determinant
criterion below records its hypotheses separately. -/
open Filter Topology MeasureTheory ContinuousLinearMap Metric Set
open scoped InnerProductSpace InnerProduct
noncomputable section
namespace Hyponormal
open Reduction FormDet Plane Selection.Stopping

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {T : H →L[ℂ] H} {D : K →L[ℂ] H} {e : K}

theorem all_inputs (ht : IsHyponormal T) (h0 : commutator T ≠ 0)
    (htr : Transitive T) : Remaining T :=
  ⟨Wave.planar_bound ht, fun _ hξ hp => Riesz.one_ball hξ hp,
    fun _ hξ => Tiles.squares htr h0 hξ⟩

theorem strong (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : StrongClaim H :=
  strong_conditional (fun _ _ ht _ h0 htr => all_inputs ht h0 htr)

theorem main (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : MainClaim H :=
  main_conditional (fun _ _ ht _ h0 htr => all_inputs ht h0 htr)

theorem theorem_1_1 (hi : ¬ FiniteDimensional ℂ H) (ht : IsHyponormal T) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M :=
  main H hi T ht

theorem theorem_1_2 (hi : ¬ FiniteDimensional ℂ H) (ht : IsHyponormal T)
    (hc : RationallyCyclic T ∨ RankOne T) :
    (∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧ ∀ S : H →L[ℂ] H, Commute S T → ⟪S v,y⟫_ℂ = 0)
     ∧ HasHyperinvariant T :=
  ⟨strong H hi T ht hc, (orthogonal_pair_iff_hyperinvariant T).mp (strong H hi T ht hc)⟩

theorem criterion_of_two_radii (ht : IsHyponormal T)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c)
    (hc : commutator T = D.comp (adjoint D))
    {L : ℝ} (hd : HSBdd D L) (h2 : TwoRadii T D) : PairExists T := by
  by_cases h0 : commutator T = 0
  · exact pair_of_commutator_zero h0 hns
  exact pair_from_two_radii ht h0 hc hd h2 (all_inputs ht h0)

theorem criterion_of_harmonic_log (ht : IsHyponormal T)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c)
    (hc : commutator T = D.comp (adjoint D))
    {L Λ : ℝ} (hd : HSBdd D L) (hg : Growth T D Λ)
    (hp : HarmonicLog T D) : PairExists T :=
  criterion_of_two_radii ht hns hc hd
    (fun a _ _ hr _ hle => FormDet.two_radii_of_pde T D hd hg hp a hr hle)

theorem corollary_5_2 (ht : IsHyponormal T) (h0 : commutator T ≠ 0)
    (htr : Transitive T) (hc : commutator T = D.comp (adjoint D))
    (he : ‖e‖ = 1) (hξ : D e ≠ 0)
    {L : ℝ} (hd : HSBdd D L) (h2 : TwoRadii T D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E N, IsCompact E ∧ E ⊆ spectrum ℂ T ∧ 0 < Gaussian.area E ∧
      Slow T (D e) E N ε ∧ ∀ a ∈ E, ∀ n ≥ N,
      0 ≤ dyadicK T D e (n+1) a - dyadicK T D e n a ∧
      dyadicK T D e (n+1) a - dyadicK T D e n a ≤ ε := by
  have : Nontrivial H := ⟨D e,0,hξ⟩
  obtain ⟨q,hq⟩ := spectrum.nonempty T
  obtain ⟨w,hw,hew⟩ := ht.furthest q
  have hp : 0 < ‖w-q‖ := by
    rw [norm_sub_rev,hew]
    exact norm_pos_iff.mpr (shift_ne h0 q)
  have hhalf := half_pos hp
  have hsep := half_lt_self hp
  obtain ⟨F⟩ := Riesz.local_formula hc he q _ hp
  exact Plane.corollary_5_2 hhalf hsep F
    (Cutoff.separated ht htr (shift_ne h0) hξ (Wave.planar_bound ht) hq hw hhalf hsep)
    (k_reflected hd he h2) hε

end Hyponormal
