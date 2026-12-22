module

public import Hyponormal.Subdivide

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Hyponormal.Tiles
open Selection Selection.Stopping

abbrev Idx (d : ℕ) := Kids 140 × Fin (4^d)

def Leaf (P : Box → Prop) (b a : Box) : Prop :=
  a.region ⊆ b.region ∧ b.n ≤ a.n ∧ P a ∧
    (a.n = b.n ∨ ∃ p : Box, p.n + 1 = a.n ∧ a.region ⊆ p.region ∧ ¬ P p)

structure Gridded {Q : Type} (box : Q → Box) (d : Q → ℕ)
    (label : ∀ a : Q, Idx (d a) → Q) where
  g : Grid Q (128*128)
  tiles : ∀ a, ∀ k ∈ g.cells a, ∃ i, g.tile a k = label a i
  partition : ∀ μ : Q → Measure ℂ,
    (∀ a, ∑ i : Idx (d a), μ (label a i) = (Fintype.card (Idx (d a)) : ℝ≥0) • μ a) →
    ∀ a, ∑ k ∈ g.cells a, μ (g.tile a k) = ((g.cells a).card : ℝ≥0) • μ a
  sep : ∀ a, ∀ k ∈ g.cells a, ∀ i j : Fin (128*128), i ≠ j →
    ∀ x y : ℂ, x ∈ (box (g.child a k i)).region → y ∈ (box (g.child a k j)).region →
      (box a).side / 256 ≤ ‖x - y‖

end Hyponormal.Tiles
