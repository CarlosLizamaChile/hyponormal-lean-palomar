module

public import Hyponormal.StoppingBoxes
public import Hyponormal.ActiveLeaf
public import Hyponormal.Reduction

@[expose] public section


/-! # One finite layer of stopped tiles

The common depth bound follows from compactness, using density of the range of
each nonzero shift. Empty squares remain in the labeling to preserve mass. -/

noncomputable section
open Set
namespace Hyponormal.Tiles
open Selection Selection.Stopping

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {ξ : H} {E : Set ℂ} {N : ℕ}

theorem layers_exist (ht : Transitive T) (h0 : commutator T ≠ 0) (hE : IsCompact E)
    (hs : Plane.Slow T ξ E N (1/1000)) (a : Node E N) : Nonempty (Layer T ξ a) := by
  obtain ⟨d, hd⟩ := uniform_stop E (weight T ξ) (a.box.n + 70) hE
    (fun k => (weight_continuous T ξ k).continuousOn)
    (fun z _ => weight_antitone T ξ z)
    (fun z _ => weight_zero T ξ z (dense_range_shift ht z (Reduction.shift_ne h0 z)))
    (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))
  have hstop : ∀ b : Box, a.box.n + 140 + d ≤ b.n → doneAt T ξ E a.box.n b := by
    rintro b hb ⟨z,hz⟩
    exact ⟨z,hz,hd (b.n - 70) (by omega) z hz.2⟩
  obtain ⟨L,hL,hμ⟩ := stop_exists hE.measurableSet a.box (doneAt T ξ E a.box.n) d hstop
  choose label hbox hstep using fun i : Idx d => active_leaf hs a i.1 (L i) (hL i)
  refine ⟨⟨d, label, hstep, ?_, ?_⟩⟩
  · intro i
    rw [hbox]
    exact (hL i).1
  · unfold MassOK
    simp only [hbox]
    exact hμ

end Hyponormal.Tiles
