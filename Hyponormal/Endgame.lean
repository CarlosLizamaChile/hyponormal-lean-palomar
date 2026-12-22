module

public import Hyponormal.Bridge
public import Hyponormal.Factor
public import Hyponormal.Local
public import Hyponormal.Normal
public import Hyponormal.Spectrum

@[expose] public section


/-! Status of the target statements.
The two target propositions below are proved in Targets.lean.
The last theorems in this file isolate sufficient conditions in terms of
finite grids, comparison of forms and local approximating integrals.
They do not assume a limit pair, a proper subspace, or orbit failure.
-/
open Filter Topology
open scoped InnerProductSpace InnerProduct
noncomputable section
namespace Hyponormal
open Selection Selection.Stopping Pairing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local instance realHilbert : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

def MainClaim (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, IsHyponormal T → HasInvariant T

def RankOne (T : H →L[ℂ] H) : Prop :=
  ∃ e : H, e ≠ 0 ∧ LinearMap.range (commutator T).toLinearMap = Submodule.span ℂ {e}

def StrongClaim (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, IsHyponormal T →
    RationallyCyclic T ∨ RankOne T → PairExists T

theorem main_from_strong (h : StrongClaim H) : MainClaim H := by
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
  exact main_of_rational_case T (fun hr => h hi T ht (.inl hr))

/-- Interface between the analytic and geometric
modules. Q is just a type of labels for squares. -/
structure GridData (T D : H →L[ℂ] H) where
  Q : Type
  M : ℕ
  grid : Grid Q M
  tree : Bridge.Tree Q M grid
  ξ : H
  root : Q
  W : ℕ → Q → H
  mass : Q → ℝ
  E : Set ℂ
  n₀ : ℕ
  B : ℝ
  L : ℝ
  cmp : Comparison T ξ D E n₀
  stop : tree.ScalarStops T ξ E n₀
  bpos : 0 < B
  lpos : 0 < L
  budget : L ^ 2 < (M : ℝ)
  small : 8 * tree.δ * M * tree.rootSide * ‖ξ‖ < ‖(D†) ξ‖
  start : tree.valid 0 root
  pos : 0 < mass root
  cap : ∀ a, mass a ≤ 1
  consistent : ∀ m, grid.Consistent (W m)
  avg : ∀ a, ∃ Z : H, Tendsto (fun m => W m a) atTop (𝓝 Z) ∧
      ⟪ξ,Z⟫_ℂ = (mass a : ℂ) ∧ (¬ tree.active a → Z = 0) ∧
      ∀ n, tree.valid n a → ‖Z‖ ≤ B * L^n ∧
        ‖((shift T (tree.centre a))†) Z‖ ≤ Real.sqrt 2 * tree.side a * (B * L^n)

/-- In the nonnormal case it suffices to construct one suitable
factor and all the analytic and geometric data for that factor. -/
def GridObligation (T : H →L[ℂ] H) : Prop :=
  commutator T ≠ 0 → Transitive T →
    ∃ D : H →L[ℂ] H, commutator T = D * D† ∧ Nonempty (GridData T D)

theorem RankOne.ne_zero {T : H →L[ℂ] H} (hr : RankOne T) : commutator T ≠ 0 := by
  obtain ⟨e,he,h⟩ := hr
  have hm : e ∈ LinearMap.range (commutator T).toLinearMap := h.symm ▸
    (show e ∈ Submodule.span ℂ {e} from Submodule.subset_span (Set.mem_singleton e))
  obtain ⟨x,hx⟩ := hm
  intro h0
  change commutator T x = e at hx
  rw [h0,zero_apply] at hx
  exact he hx.symm

theorem pair_from_grid_obligation {T : H →L[ℂ] H}
    (h0 : commutator T = 0 → PairExists T) (hg : GridObligation T) : PairExists T := by
  by_contra h
  obtain ⟨D,hD,⟨d⟩⟩ := hg (fun hC => h (h0 hC)) (transitive_of_no_pair h)
  have he : (T†).comp T = T.comp (T†) + D.comp (D†) := by
    rw [commutator,sub_eq_iff_eq_add] at hD
    rw [add_comm]
    exact hD
  exact h ((orthogonal_pair_iff_hyperinvariant T).mpr
    (d.tree.from_comparison d.ξ d.root d.W d.mass he d.cmp d.stop d.bpos d.lpos
      d.budget d.small d.start d.pos d.cap d.consistent d.avg))

theorem strong_from_grid_construction
    (hg : ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, IsHyponormal T →
      RationallyCyclic T ∨ RankOne T → GridObligation T) :
    StrongClaim H := by
  intro hi T ht hc
  apply pair_from_grid_obligation _ (hg hi T ht hc)
  intro h0
  rcases hc with h|h
  · exact pair_of_commutator_zero h0 (rational_nonscalar hi h)
  · exact (h.ne_zero h0).elim

theorem main_from_grid_construction
    (hg : ¬ FiniteDimensional ℂ H → ∀ T : H →L[ℂ] H, IsHyponormal T →
      RationallyCyclic T → GridObligation T) :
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
  exact main_of_rational_case T (fun hc => pair_from_grid_obligation
    (fun he => pair_of_commutator_zero he (rational_nonscalar hi hc)) (hg hi T ht hc))

/-- Lemma 3.1, using precisely a germ of the equation at the spectral point. -/
theorem local_analytic {T : H →L[ℂ] H} (ht : IsHyponormal T) (hd : Transitive T)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c)
    {z : ℂ} (hz : z ∈ spectrum ℂ T) {x : H} {G : ℂ → H}
    (hg : AnalyticAt ℂ G z) (he : ∀ᶠ w in 𝓝 z, A T w (G w) = x) : x = 0 := by
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hg.eventually_analyticAt.and he)
  refine local_equation ht hd hz (fun h0 => hns z (sub_eq_zero.mp h0).symm)
    hr (G := G) ?_ (fun w hw => (h hw).2)
  exact fun _ hw => (h hw).1.differentiableAt.differentiableWithinAt
end Hyponormal
