module

public import Hyponormal.TileBase

@[expose] public section


/-! # Stopping squares with exact multiplicity in the normalized measure

A label may occur more than once. Each halted branch repeats its square once per
remaining fine cell, so a uniform average still gives the original measure. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Hyponormal.Tiles

private lemma sum_descendants {E : Set ℂ} (b : Box) (k : ℕ)
    (hsum : ∑ i : Kids k, (b.cut k i).μ E = (Fintype.card (Kids k) : ℝ≥0) • b.μ E)
    {J : Type} [Fintype J] (A : Kids k → J → Box)
    (ha : ∀ i, ∑ j, (A i j).μ E = (Fintype.card J : ℝ≥0) • (b.cut k i).μ E) :
    ∑ ij : Kids k × J, (A ij.1 ij.2).μ E = (Fintype.card (Kids k × J) : ℝ≥0) • b.μ E := by
  rw [Fintype.sum_prod_type]
  simp only [ha]
  rw [← Finset.smul_sum, hsum, ← mul_smul, mul_comm, Fintype.card_prod (Kids k) J, Nat.cast_mul]

private lemma stop_const {E : Set ℂ} {P : Box → Prop} {b : Box} (hp : P b) (d : ℕ) :
    ∃ L : Fin (4^d) → Box, (∀ i, Leaf P b (L i)) ∧
      ∑ i, (L i).μ E = (Fintype.card (Fin (4^d)) : ℝ≥0) • b.μ E := by
  refine ⟨fun _ => b, fun _ => ⟨Subset.rfl, le_rfl, hp, Or.inl rfl⟩, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

/-- Adaptive subdivision, including the possibility of stopping at the root. -/
theorem stop_from {E : Set ℂ} (hE : MeasurableSet E)
    (b : Box) (P : Box → Prop) (d : ℕ) (hs : ∀ a : Box, b.n + d ≤ a.n → P a) :
    ∃ L : Fin (4^d) → Box, (∀ i, Leaf P b (L i)) ∧
      ∑ i, (L i).μ E = (Fintype.card (Fin (4^d)) : ℝ≥0) • b.μ E := by
  induction d generalizing b with
  | zero => exact stop_const (hs b (by simp)) _
  | succ d ih =>
    by_cases hp : P b
    · exact stop_const hp _
    have hchildren := fun i : Kids 1 => ih (b.cut 1 i) (fun a ha => hs a (by
      change b.n + 1 + d ≤ a.n at ha
      omega))
    choose A hA hμ using hchildren
    let e : Fin (4^(d+1)) ≃ Kids 1 × Fin (4^d) := Fintype.equivOfCardEq (by
      simp only [Kids, Fintype.card_prod, Fintype.card_fin, pow_succ' (4:ℕ) d, pow_one])
    refine ⟨fun i => A (e i).1 (e i).2, ?_, ?_⟩
    · intro i
      obtain ⟨hr, hn, ha, hh⟩ := hA (e i).1 (e i).2
      change b.n + 1 ≤ _ at hn
      refine ⟨hr.trans (b.cut_subset 1 (e i).1), Nat.le_of_succ_le hn, ha, Or.inr ?_⟩
      rcases hh with he | hex
      · exact ⟨b, he.symm, hr.trans (b.cut_subset 1 (e i).1), hp⟩
      · exact hex
    · rw [e.sum_comp (fun ij => (A ij.1 ij.2).μ E), Fintype.card_congr e]
      exact sum_descendants b 1 (b.sum_cut 1 hE) A hμ

/-- First perform 140 fixed dyadic subdivisions, then stop adaptively. -/
theorem stop_exists {E : Set ℂ} (hE : MeasurableSet E)
    (b : Box) (P : Box → Prop) (d : ℕ) (hs : ∀ a : Box, b.n + 140 + d ≤ a.n → P a) :
    ∃ L : Idx d → Box, (∀ i, Leaf P (b.cut 140 i.1) (L i)) ∧
      ∑ i, (L i).μ E = (Fintype.card (Idx d) : ℝ≥0) • b.μ E := by
  have hchildren := fun i : Kids 140 => stop_from hE (b.cut 140 i) P d hs
  choose A hA hμ using hchildren
  exact ⟨fun i => A i.1 i.2, fun i => hA i.1 i.2, sum_descendants b 140 (b.sum_cut 140 hE) A hμ⟩

end Hyponormal.Tiles
