module

public import Hyponormal.Box

@[expose] public section


/-! # Exact subdivision of normalized half-open dyadic squares -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
namespace Hyponormal.Tiles
open Selection.Stopping

abbrev Kids (k : ℕ) := Fin (2^k) × Fin (2^k)

def Box.cut (b : Box) (k : ℕ) (i : Kids k) : Box :=
  ⟨⟨b.o.re + b.side * i.1.val / (2:ℝ)^k, b.o.im + b.side * i.2.val / (2:ℝ)^k⟩, b.n + k⟩

namespace Box
variable (b : Box) (k : ℕ)

theorem cut_side (i : Kids k) : (b.cut k i).side = b.side / 2 ^ k := by
  change rad (b.n + k) = rad b.n / 2 ^ k
  rw [rad_mul, show rad k = 1 / 2 ^ k by simp [rad]]
  ring

private theorem coord {s : ℝ} (hs : 0 < s) (x a : ℝ) (i : Fin (2 ^ k)) :
    (a + s * i.val / (2:ℝ)^k ≤ x ∧ x < a + s * i.val / (2:ℝ)^k + s / (2:ℝ)^k) ↔
    (a ≤ x ∧ x < a + s) ∧ ⌊(x-a) / (s / (2:ℝ)^k)⌋₊ = i.val := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hr : 0 < s / (2:ℝ)^k := div_pos hs hp
  have hu : (2:ℝ)^k * (s / (2:ℝ)^k) = s := by field_simp
  have hi : (i.val : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast i.isLt
  have he : s * (i.val : ℝ) / (2:ℝ)^k = i.val * (s / (2:ℝ)^k) := by ring
  rw [he]
  constructor
  · rintro ⟨hl, hh⟩
    have hx : a ≤ x := le_trans (le_add_of_nonneg_right (by positivity)) hl
    refine ⟨⟨hx, ?_⟩, (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hx) hr.le)).2
      ⟨(le_div_iff₀ hr).2 ?_, (div_lt_iff₀ hr).2 ?_⟩⟩
    · linarith [mul_le_mul_of_nonneg_right hi hr.le]
    · linarith
    · linarith
  · rintro ⟨⟨hx, _⟩, heq⟩
    obtain ⟨hl, hh⟩ := (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hx) hr.le)).1 heq
    rw [le_div_iff₀ hr] at hl
    rw [div_lt_iff₀ hr] at hh
    constructor <;> linarith

private theorem mem_cut (i : Kids k) (z : ℂ) :
    z ∈ (b.cut k i).region ↔ z ∈ b.region ∧
      ⌊(z.re - b.o.re) / (b.side / (2:ℝ)^k)⌋₊ = i.1.val ∧
      ⌊(z.im - b.o.im) / (b.side / (2:ℝ)^k)⌋₊ = i.2.val := by
  simp only [region, mem_ofPred_eq, cut_side]
  have hs : 0 < b.side := rad_pos _
  simp only [cut, coord k hs]
  tauto

theorem cut_subset (i : Kids k) : (b.cut k i).region ⊆ b.region :=
  fun z hz => ((b.mem_cut k i z).mp hz).1

theorem cut_disjoint {i j : Kids k} (hne : i ≠ j) :
    Disjoint (b.cut k i).region (b.cut k j).region := by
  rw [Set.disjoint_left]
  intro z hi hj
  obtain ⟨-, hix, hiy⟩ := (b.mem_cut k i z).1 hi
  obtain ⟨-, hjx, hjy⟩ := (b.mem_cut k j z).1 hj
  exact hne (Prod.ext (Fin.ext (hix.symm.trans hjx)) (Fin.ext (hiy.symm.trans hjy)))

private theorem index_lt {x a : ℝ} (hx : a ≤ x ∧ x < a + b.side) :
    ⌊(x - a) / (b.side / (2:ℝ)^k)⌋₊ < 2 ^ k := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hs : 0 < b.side := rad_pos _
  have hr := div_pos hs hp
  rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr hx.1) hr.le), div_lt_iff₀ hr]
  push_cast
  rw [mul_div_cancel₀ _ hp.ne']
  linarith [hx.2]

theorem iUnion_cut : (⋃ i : Kids k, (b.cut k i).region) = b.region := by
  refine Set.Subset.antisymm (iUnion_subset (b.cut_subset k)) ?_
  intro z hz
  let i : Kids k := (⟨_, b.index_lt k hz.1⟩, ⟨_, b.index_lt k hz.2⟩)
  exact mem_iUnion.mpr ⟨i, (b.mem_cut k i z).mpr ⟨hz, rfl, rfl⟩⟩

theorem cut_c (i : Kids k) :
    (b.cut k i).c = (Fintype.card (Kids k) : ℝ≥0) * b.c := by
  have hs : 0 < b.side := rad_pos _
  apply NNReal.eq
  change Real.pi / (b.cut k i).side ^ 2 =
    ((Fintype.card (Kids k) : ℝ≥0) : ℝ) * (Real.pi / b.side ^ 2)
  rw [NNReal.coe_natCast, cut_side]
  simp only [Kids, Fintype.card_prod, Fintype.card_fin]
  push_cast
  field_simp

/-- A partition identity for the actual normalized restricted measures, including
the case when some or all children have zero mass. -/
theorem sum_cut {E : Set ℂ} (hE : MeasurableSet E) :
    ∑ i : Kids k, (b.cut k i).μ E = (Fintype.card (Kids k) : ℝ≥0) • b.μ E := by
  have hd : Pairwise (Function.onFun Disjoint (fun i : Kids k => (b.cut k i).part E)) := by
    intro i j hne
    exact (b.cut_disjoint k hne).mono inter_subset_left inter_subset_left
  have hm : ∀ i : Kids k, MeasurableSet ((b.cut k i).part E) := by
    intro i
    exact ((MeasurableSet.inter
      ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
        (measurableSet_lt Complex.continuous_re.measurable measurable_const))
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_lt Complex.continuous_im.measurable measurable_const))).inter hE)
  have hu : (⋃ i : Kids k, (b.cut k i).part E) = b.part E := by
    simp only [part, ← iUnion_inter, iUnion_cut]
  simp_rw [μ, ScalarDefect.Cells.μ, cut_c]
  rw [← Finset.smul_sum, ← Measure.sum_fintype, ← Measure.restrict_iUnion hd hm, hu, mul_smul]

end Box
end Hyponormal.Tiles
