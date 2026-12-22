module

public import Hyponormal.TileBase

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Hyponormal.Tiles
open Selection Selection.Stopping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {ξ : H} {E : Set ℂ} {N : ℕ}

structure Node (E : Set ℂ) (N : ℕ) where
  box : Box
  outer : ℕ
  centre : ℂ
  tail : N ≤ box.n
  own : (box.part E).Nonempty → centre ∈ box.part E

def Node.active (a : Node E N) := (a.box.part E).Nonempty
def Node.j (a : Node E N) := a.box.n - 70

structure Step (T : H →L[ℂ] H) (ξ : H) (a b : Node E N) : Prop where
  sub : b.box.region ⊆ a.box.region
  outer : b.outer = a.box.n + 70
  depth : a.box.n + 140 ≤ b.box.n
  test : b.active → weight T ξ b.j b.centre ≤ weight T ξ b.outer b.centre / 128
  keep : ∀ z ∈ b.box.part E, weight T ξ a.box.n z / 2048 ≤ weight T ξ b.box.n z

def doneAt (T : H →L[ℂ] H) (ξ : H) (E : Set ℂ) (n : ℕ) (b : Box) :=
  (b.part E).Nonempty → ∃ z ∈ b.part E,
    weight T ξ (b.n-70) z ≤ weight T ξ (n+70) z / 128

def MassOK {ι : Type} [Fintype ι] (a : Node E N) (l : ι → Node E N) : Prop :=
  ∑ i, (l i).box.μ E = (Fintype.card ι : ℝ≥0) • a.box.μ E

structure Layer (T : H →L[ℂ] H) (ξ : H) (a : Node E N) where
  d : ℕ
  label : Idx d → Node E N
  step : ∀ i, Step T ξ a (label i)
  sub : ∀ i, (label i).box.region ⊆ (a.box.cut 140 i.1).region
  partition : MassOK a label

end Hyponormal.Tiles
