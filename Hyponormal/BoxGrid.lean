module

public import Hyponormal.TileBase

@[expose] public section


/-! # Translation grid for stopped dyadic squares

Each index records a level-140 square and an additional label inside it.
The translations permute the first coordinate and keep the second.
The area identity survives this reindexing, including repeated labels.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace Hyponormal.Tiles
open Selection Selection.Stopping
namespace BoxGrid

abbrev stride := 2^133
theorem stride_pos : 0 < stride := by unfold stride; positivity

/-- The mesh and the box subdivision have identical lower-left corners. -/
private lemma sample_eq (b : Box) (u : Mesh.Cell stride) :
    Mesh.sample b.o b.side u = (b.cut 140 u).o := by
  have h : 128 * (stride:ℝ) = 2^140 := by norm_num [stride]
  simp only [Mesh.sample, Mesh.axis, Box.cut, h]

private lemma cut_size (b : Box) (u : Kids 140) :
    (b.cut 140 u).side ≤ rad 70 * rad 70 * b.side := by
  change rad (b.n + 140) ≤ _ * rad b.n
  rw [rad_mul, ← rad_mul 70 70, mul_comm]

private lemma sample_mem (b : Box) (u : Mesh.Cell stride) :
    InSquare (Mesh.sample b.o b.side u) (b.cut 140 u).o (b.cut 140 u).side := by
  rw [sample_eq]
  have hs : 0 ≤ (b.cut 140 u).side := (rad_pos _).le
  exact ⟨⟨le_rfl, le_add_of_nonneg_right hs⟩,le_rfl,le_add_of_nonneg_right hs⟩

private lemma region_mem {b : Box} {x : ℂ} (hx : x ∈ b.region) :
    InSquare x b.o b.side :=
  ⟨⟨hx.1.1,hx.1.2.le⟩,hx.2.1,hx.2.2.le⟩

theorem cut_separation (b : Box) (u : Mesh.Cell stride) {i j : Mesh.Index}
    (hij : i ≠ j) (x y : ℂ)
    (hx : x ∈ (b.cut 140 (Mesh.shifted stride_pos u i)).region)
    (hy : y ∈ (b.cut 140 (Mesh.shifted stride_pos u j)).region) :
    b.side / 256 ≤ ‖x-y‖ := by
  rw [← Complex.dist_eq]
  exact Mesh.piece_separation stride_pos b.o (s := b.side) (rad_pos b.n)
    u hij (cut_size b _) (cut_size b _) (sample_mem b _) (sample_mem b _)
    (region_mem hx) (region_mem hy)

abbrev J := Fin (128*128)

def rotate (m : ℕ) (j : J) : Equiv.Perm (Idx m) :=
  let i := finProdFinEquiv.symm j
  letI : NeZero (128*stride) := ⟨(Nat.mul_pos (by decide) stride_pos).ne'⟩
  Equiv.prodCongr (Equiv.addRight
    ((Mesh.offset stride_pos i.1,Mesh.offset stride_pos i.2) : Mesh.Cell stride))
    (Equiv.refl (Fin (4^m)))

lemma rotate_fst (m : ℕ) (j : J) (u : Idx m) :
    (rotate m j u).1 =
      Mesh.shifted stride_pos u.1 (finProdFinEquiv.symm j) := rfl

abbrev count (m : ℕ) := Fintype.card (Idx m)
def decode (m : ℕ) : Fin (count m) ≃ Idx m := (Fintype.equivFin (Idx m)).symm

def shift (m : ℕ) (j : J) : Equiv.Perm (Fin (count m)) :=
  (decode m).trans ((rotate m j).trans (decode m).symm)

lemma count_pos (m : ℕ) : 0 < count m := by
  exact Fintype.card_pos_iff.mpr
    ⟨((⟨0,by positivity⟩,⟨0,by positivity⟩),⟨0,by positivity⟩)⟩

variable {Q : Type} (d : Q → ℕ) (label : ∀ a : Q, Idx (d a) → Q)

def grid : Grid Q (128*128) where
  cells a := Finset.range (count (d a))
  nonempty a := Finset.nonempty_range_iff.mpr (count_pos (d a)).ne'
  tile a k := if hk : k < count (d a) then label a (decode _ ⟨k,hk⟩) else a
  shift a j := Mesh.extend (shift (d a) j)
  perm a j := Mesh.extend_bijOn (shift (d a) j)

lemma tile (a : Q) (k : Fin (count (d a))) :
    (grid d label).tile a k.val = label a (decode (d a) k) := by
  simp only [grid, dite_eq_left k.isLt, Fin.eta]

lemma child (a : Q) (k : Fin (count (d a))) (j : J) :
    (grid d label).child a k.val j =
      label a (rotate (d a) j (decode (d a) k)) := by
  let p := shift (d a) j
  have hk : (grid d label).shift a j k.val = (p k).val := by
    simp only [grid, Mesh.extend, dite_eq_left k.isLt, Fin.eta, p]
  rw [Grid.child,hk,tile]
  simp only [p, shift, Equiv.trans_apply, Equiv.apply_symm_apply]

lemma partition (μ : Q → Measure ℂ)
    (hμ : ∀ a, ∑ i : Idx (d a), μ (label a i) = (Fintype.card (Idx (d a)) : ℝ≥0) • μ a)
    (a : Q) :
    ∑ k ∈ (grid d label).cells a, μ ((grid d label).tile a k) =
      (((grid d label).cells a).card : ℝ≥0) • μ a := by
  change (∑ k ∈ Finset.range (count (d a)), μ ((grid d label).tile a k)) =
    ((Finset.range (count (d a))).card : ℝ≥0) • μ a
  rw [Finset.card_range,Finset.sum_range]
  refine Eq.trans ?_ (hμ a)
  refine Fintype.sum_equiv (decode (d a)) _ _ ?_
  intro k
  rw [tile]

end BoxGrid

/-- Each fixed translation is a permutation, so the normalized partition
identity can be used directly in the grid selection argument. -/
theorem grid_exists {Q : Type} (box : Q → Box) (d : Q → ℕ)
    (label : ∀ a : Q, Idx (d a) → Q)
    (h : ∀ a i, (box (label a i)).region ⊆ ((box a).cut 140 i.1).region) :
    Nonempty (Gridded box d label) := by
  refine ⟨⟨BoxGrid.grid d label,?_,BoxGrid.partition d label,?_⟩⟩
  · intro a k hk
    have hlt : k < BoxGrid.count (d a) := Finset.mem_range.mp hk
    exact ⟨_,BoxGrid.tile d label a ⟨k,hlt⟩⟩
  · intro a k hk i j hij x y hx hy
    have hlt : k < BoxGrid.count (d a) := Finset.mem_range.mp hk
    let k' : Fin (BoxGrid.count (d a)) := ⟨k,hlt⟩
    rw [BoxGrid.child d label a k' i] at hx
    rw [BoxGrid.child d label a k' j] at hy
    have hx' := h a _ hx
    have hy' := h a _ hy
    rw [BoxGrid.rotate_fst] at hx' hy'
    exact BoxGrid.cut_separation (box a) (BoxGrid.decode _ k').1
      (fun he => hij (finProdFinEquiv.symm.injective he)) x y hx' hy'

end Hyponormal.Tiles
