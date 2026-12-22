module

public import Hyponormal.TileNode
public import Hyponormal.SlowSet

@[expose] public section

noncomputable section
open Set
namespace Hyponormal.Tiles
open Selection Selection.Stopping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {ξ : H} {E : Set ℂ} {N : ℕ}

/-! # The stopping test and preservation of the lower bound at every point

A stopped square meeting E supplies a witness for the operator comparison.
For the lower bound at any point z of the square, the failed test on
its immediate predecessor holds at z itself. The two centres in the
retained-mass lemma can therefore both be taken equal to z.
-/

private lemma choose_witness (n : ℕ) (b : Box) (hd : doneAt T ξ E n b) :
    ∃ u : ℂ, ((b.part E).Nonempty → u ∈ b.part E) ∧
      ((b.part E).Nonempty → weight T ξ (b.n-70) u ≤ weight T ξ (n+70) u / 128) := by
  by_cases h : (b.part E).Nonempty
  · obtain ⟨u,hu,hv⟩ := hd h
    exact ⟨u,fun _ => hu,fun _ => hv⟩
  · exact ⟨0,fun hx => (h hx).elim,fun hx => (h hx).elim⟩

private lemma preserve (hs : Plane.Slow T ξ E N (1/1000)) (a : Node E N)
    (i : Kids 140) (b : Box) (hb : Leaf (doneAt T ξ E a.box.n) (a.box.cut 140 i) b)
    (z : ℂ) (hz : z ∈ b.part E) :
    weight T ξ a.box.n z / 2048 ≤ weight T ξ b.n z := by
  obtain ⟨_,hd,ht,hp⟩ := hb
  change a.box.n + 140 ≤ b.n at hd
  have hne : b.n ≠ a.box.n + 140 := by
    intro h0
    obtain ⟨w,_,hw⟩ := ht ⟨z,hz⟩
    rw [show b.n - 70 = a.box.n + 70 by omega] at hw
    linarith only [hw, weight_pos T ξ (a.box.n+70) w]
  rcases hp with h0 | ⟨p,hn,hsub,hfail⟩
  · exact (hne h0).elim
  · have hm : z ∈ p.part E := ⟨hsub hz.1,hz.2⟩
    have ha : weight T ξ (a.box.n+70) z / 128 < weight T ξ (p.n-70) z := by
      by_contra! h
      exact hfail (fun _ => ⟨z,hm,h⟩)
    let m := p.n - (a.box.n+140)
    have hx : p.n - 70 = a.box.n + 70 + m := by dsimp [m]; omega
    have hy : b.n = a.box.n + 70 + m + 1 + 70 := by dsimp [m]; omega
    rw [hx] at ha
    rw [hy]
    apply retained_mass (weight T ξ) a.box.n m z z _ _ _ _ ha
    · intro k _
      exact ⟨(weight_pos _ _ _ _).le,(weight_pos _ _ _ _).le⟩
    · intro k hk
      rw [neg_div]
      exact hs z hz.2 k (a.tail.trans hk)
    · intro k _
      simp
    · rw [dist_self]
      exact mul_nonneg (by norm_num) (rad_pos _).le

theorem active_leaf (hs : Plane.Slow T ξ E N (1/1000)) (a : Node E N) (i : Kids 140)
    (b : Box) (hb : Leaf (doneAt T ξ E a.box.n) (a.box.cut 140 i) b) :
    ∃ c : Node E N, c.box = b ∧ Step T ξ a c := by
  obtain ⟨u,hu,hv⟩ := choose_witness _ _ hb.2.2.1
  have hd : a.box.n + 140 ≤ b.n := hb.2.1
  have ht := a.tail.trans ((Nat.le_add_right _ _).trans hd)
  refine ⟨⟨b,a.box.n + 70,u,ht,hu⟩,rfl,?_⟩
  exact ⟨hb.1.trans (a.box.cut_subset 140 i),rfl,hd,hv,preserve hs a i b hb⟩

end Hyponormal.Tiles
