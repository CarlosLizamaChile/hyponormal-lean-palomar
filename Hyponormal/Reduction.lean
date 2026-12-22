module

public import Hyponormal.Cutoff
public import Hyponormal.LocalTree
public import Hyponormal.FormDet

@[expose] public section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ENNReal
noncomputable section
namespace Hyponormal.Reduction
open Cutoff Selection.Stopping Plane Correction

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : H →L[ℂ] H} {D : F →L[ℂ] H} {e : F} {ξ : H}

/-- Single-scale inputs left by Sections 3, 5 and 8.
This geometric construction does not assume limits of vectors, global
selection of a path, the dual field, or orthogonality. -/
def Squares (T : H →L[ℂ] H) (ξ : H) : Prop :=
  ∀ (E : Set ℂ) (N : ℕ), IsCompact E → E ⊆ spectrum ℂ T → 0 < Hyponormal.Gaussian.area E →
    Slow T ξ E N (1/1000) → Nonempty (LocalTree.Scheme T ξ E N)

/-- A single local representation around a single spectral point suffices. -/
def OneBall (T : H →L[ℂ] H) (ξ : H) : Prop :=
  ∃ q ∈ spectrum ℂ T, ∃ R : ℝ, 0 < R ∧ Nonempty (LocalFormula T ξ q R)

lemma shift_ne (hc : commutator T ≠ 0) (z : ℂ) : Hyponormal.A T z ≠ 0 := by
  intro h
  have he : T = algebraMap ℂ (H →L[ℂ] H) z := (sub_eq_zero.mp h).symm
  apply hc
  rw [commutator,he,sub_eq_zero]
  exact (Algebra.commutes z _).symm

theorem common_centres (ht : IsHyponormal T) (hc : commutator T ≠ 0)
    (htr : Transitive T) (hξ : ξ ≠ 0) (hg : PlanarBound T) (hf : OneBall T ξ) :
    ∃ E N, IsCompact E ∧ E ⊆ spectrum ℂ T ∧ 0 < Hyponormal.Gaussian.area E ∧
      Slow T ξ E N (1/1000) := by
  have : Nontrivial H := ⟨ξ,0,hξ⟩
  obtain ⟨q,hq,R,hR,⟨Fq⟩⟩ := hf
  obtain ⟨w,hw,he⟩ := ht.furthest q
  have hp : 0 < ‖w-q‖ := by
    rw [norm_sub_rev,he]
    exact norm_pos_iff.mpr (shift_ne hc q)
  let d := min R ‖w-q‖ / 2
  have hd : 0 < d := half_pos (lt_min hR hp)
  have hdR : d < R := by unfold d; linarith [min_le_left R ‖w-q‖]
  have hsep : d < ‖w-q‖ := by unfold d; linarith [min_le_right R ‖w-q‖]
  exact slow_set hd hdR Fq
    (separated ht htr (shift_ne hc) hξ hg hq hw hd hsep) (by norm_num)

/-- The rank-one branch of 1.2, conditional only on the three displayed
inputs. The Riesz and square hypotheses concern the actual factor column. -/
theorem rank_one (ht : IsHyponormal T) (hr : RankOne T)
    (hg : PlanarBound T)
    (input : Transitive T → ∀ C : ℂ →L[ℂ] H, C 1 ≠ 0 →
      commutator T = C.comp (adjoint C) → OneBall T (C 1) ∧ Squares T (C 1)) :
    PairExists T := by
  by_contra h
  have htr := transitive_of_no_pair h
  obtain ⟨C,hC,hc⟩ := ScalarDefect.factor ht hr
  obtain ⟨hf,hsq⟩ := input htr C hC hc
  obtain ⟨E,N,hE,hsub,hpos,hs⟩ := common_centres ht hr.ne_zero htr hC hg hf
  obtain ⟨g⟩ := hsq E N hE hsub hpos hs
  exact h ((orthogonal_pair_iff_hyperinvariant T).mpr
    (LocalTree.from_cells hc hg norm_one hE (by simpa only [Slow,neg_div] using hs)
      (ScalarDefect.comparison C T E N) (LocalTree.scalarDual hc E N) g))

/-- The determinant needed in the comparison can be taken to be the
supremum of finite orthonormal sections, defined in FormDet. -/
def TwoRadii (T : H →L[ℂ] H) (D : F →L[ℂ] H) : Prop :=
  ∀ a : ℂ, ∀ r R : ℝ, ∀ hr : 0 < r, ∀ hR : 0 < R, r ≤ R →
    r^2 * FormDet.det (J (Hyponormal.A T a) D hr) ≤ R^2 * FormDet.det (J (Hyponormal.A T a) D hR)

theorem schur_data {L : ℝ} (hD : FormDet.HSBdd D L) (he : ‖e‖ = 1)
    (h2 : TwoRadii T D) (a : ℂ) (i j : ℕ) (hij : i ≤ j) :
    let Bi := J (Hyponormal.A T a) D (rad_pos i)
    let Bj := J (Hyponormal.A T a) D (rad_pos j)
    (0 ≤ FormDet.k Bj e - FormDet.k Bi e ∧ FormDet.k Bj e - FormDet.k Bi e ≤
      Real.log (weight T (D e) i a / weight T (D e) j a)) ∧
    ∀ x : F, FormDet.K Bi e x ≤ FormDet.K Bj e x ∧
      FormDet.K Bj e x ≤ (weight T (D e) i a / weight T (D e) j a) * FormDet.K Bi e x := by
  dsimp only
  rw [Oscillation.weight_eq_b, Oscillation.weight_eq_b]
  exact FormDet.J_two_radii (Hyponormal.A T a) D he (rad_pos j) (rad_pos i) (rad_anti hij)
    (FormDet.J_bounded _ _ _ hD) (FormDet.J_bounded _ _ _ hD)
    (h2 a _ _ _ _ (rad_anti hij))

theorem k_reflected {L : ℝ} (hD : FormDet.HSBdd D L) (he : ‖e‖ = 1)
    (h2 : TwoRadii T D) :
    Reflected T (D e) (fun n a => FormDet.k (J (Hyponormal.A T a) D (rad_pos n)) e) :=
  fun n a => (schur_data hD he h2 a n (n+1) (Nat.le_succ n)).1

end Hyponormal.Reduction
