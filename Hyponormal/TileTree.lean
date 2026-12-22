module

public import Hyponormal.TileNode

@[expose] public section


/-! # The stopped dyadic squares form a separated tree -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Hyponormal.Tiles
open Selection Selection.Stopping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {ξ : H} {E : Set ℂ} {N : ℕ}

variable (root : Node E N) (L : ∀ a : Node E N, Layer T ξ a)
  (g : Gridded Node.box (fun a => (L a).d) (fun a => (L a).label))

theorem tile_step (a : Node E N) (k : ℕ) (hk : k ∈ g.g.cells a) :
    Step T ξ a (g.g.tile a k) := by
  obtain ⟨i, hi⟩ := g.tiles a k hk
  rw [hi]
  exact (L a).step i

/-- Only nodes reached by a sequence of actual tiles are valid. -/
def reached (grid : Grid (Node E N) (128*128)) : ℕ → Node E N → Prop
  | 0, a => a = root
  | n+1, a => ∃ p, reached grid n p ∧ ∃ k ∈ grid.cells p, grid.tile p k = a

lemma side_bound (n : ℕ) (a : Node E N) (h : reached root g.g n a) :
    a.box.side ≤ root.box.side := by
  induction n generalizing a with
  | zero =>
    change a = root at h
    rw [h]
  | succ n ih =>
    obtain ⟨p, hp, k, hk, rfl⟩ := h
    exact (rad_anti ((Nat.le_add_right _ _).trans (tile_step L g p k hk).depth)).trans (ih p hp)

lemma diam_part (a : Node E N) (b : ℂ) (hb : b ∈ a.box.region ∧ a.active) :
    ‖a.centre - b‖ ≤ 2 * a.box.side := by
  rw [← Complex.dist_eq]
  exact same_square (a.box.inSquare (a.own hb.2).1) (a.box.inSquare hb.1)

private lemma indices {a b : Node E N} (h : Step T ξ a b) : N ≤ b.outer ∧ b.outer ≤ b.j := by
  rw [h.outer, Node.j]
  have := a.tail
  have := h.depth
  omega

lemma scales {a b : Node E N} (h : Step T ξ a b) :
    0 < rad b.j ∧ 0 < rad b.outer ∧ rad b.outer ≤ rad 70 * a.box.side ∧
      rad b.j ≤ rad b.outer ∧ b.box.side ≤ rad 70 * rad b.j ∧
      b.box.side ≤ rad 70 * rad 70 * a.box.side ∧ (b.active → rad b.j < rad b.outer) := by
  have hd := h.depth
  have hij := (indices h).2
  refine ⟨rad_pos _, rad_pos _, ?_, rad_anti hij, ?_, ?_, ?_⟩
  · rw [h.outer, rad_mul, Box.side, mul_comm]
  · rw [Box.side, ← rad_mul]
    exact rad_anti (by unfold Node.j; omega)
  · rw [Box.side, Box.side, ← rad_mul, ← rad_mul]
    exact rad_anti (by omega)
  · intro ha
    have hne : b.outer ≠ b.j := by
      intro heq
      have ht := h.test ha
      rw [← heq] at ht
      linarith only [ht, weight_pos T ξ b.outer b.centre]
    calc
      rad b.j ≤ rad (b.outer + 1) := rad_anti (by omega)
      _ < rad b.outer := by rw [rad_step]; linarith only [rad_pos b.outer]

/-- Inactive tiles have no points to test. All parameters are shared with
the exact rate estimate of the pairing argument. -/
def tree : Bridge.Tree (Node E N) (128*128) g.g where
  valid := reached root g.g
  q := 128
  β := rad 70
  δ := rad 70
  l := rad 70 * rad 70
  rootSide := root.box.side
  hM := by norm_num
  hq := by norm_num
  hβ := (rad_pos _).le
  hδ := (rad_pos _).le
  hδ1 := by norm_num [rad]
  hl := mul_nonneg (rad_pos _).le (rad_pos _).le
  hld := mul_le_of_le_one_right (rad_pos _).le (by norm_num [rad])
  hMl := by rw [Stopping.scale]; exact Pairing.rates.2.1
  hℓ := rad_pos _
  hρ := by rw [Stopping.scale]; exact Pairing.rates.1
  hMρ := by rw [Stopping.scale]; exact Pairing.rates.2.2.1
  active := Node.active
  centre := Node.centre
  side := fun a => a.box.side
  contains := fun a b => b ∈ a.box.region ∧ a.active
  r := fun a => rad a.j
  R := fun a => rad a.outer
  pos := fun _ _ _ => rad_pos _
  bound := side_bound root L g
  own := fun _ a _ ha => ⟨(a.own ha).1,ha⟩
  diam := fun _ a _ => diam_part a
  stays := fun _ a ha k hk => ⟨a, ha, k, hk, rfl⟩
  radii := fun _ a _ k hk => scales (tile_step L g a k hk)
  nested := by
    intro _ a _ k hk c
    have hs : c.box.part E ⊆ a.box.part E :=
      fun _ hb => ⟨(tile_step L g a k hk).sub hb.1, hb.2⟩
    exact ⟨fun ha => Set.Nonempty.mono hs ha, fun _ hb => ⟨(tile_step L g a k hk).sub hb.1,Set.Nonempty.mono hs hb.2⟩⟩
  sep := by
    intro _ a _ k hk i j hij x y hx hy
    rw [show (2:ℝ)*128 = 256 by norm_num]
    exact g.sep a k hk i j hij x y hx.1 hy.1

theorem scalar_stops : (tree root L g).ScalarStops T ξ E N := by
  intro _ a _ k hk c ha
  have hs : Step T ξ a c := tile_step L g a k hk
  exact ⟨c.outer, c.j, (indices hs).1, (indices hs).2, (c.own ha).2,
    rfl, rfl, hs.test ha⟩

end Hyponormal.Tiles
