module

public import Hyponormal.RankOne
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section


/-! # Half-open dyadic squares and the normalized planar measure in §8 -/

noncomputable section
open MeasureTheory Set Metric
open scoped NNReal ENNReal
namespace Hyponormal.Tiles
open Selection.Stopping

structure Box where
  o : ℂ
  n : ℕ

def Box.side (b : Box) := rad b.n
def Box.region (b : Box) : Set ℂ :=
  {z | (b.o.re ≤ z.re ∧ z.re < b.o.re + b.side) ∧
    (b.o.im ≤ z.im ∧ z.im < b.o.im + b.side)}
def Box.part (b : Box) (E : Set ℂ) := b.region ∩ E
def Box.c (b : Box) : ℝ≥0 := ⟨Real.pi / b.side^2, by positivity⟩
def Box.μ (b : Box) (E : Set ℂ) := ScalarDefect.Cells.μ b.c (b.part E)

namespace Box
variable (b : Box)

lemma side_pos : 0 < b.side := rad_pos b.n

lemma measurable_region : MeasurableSet b.region := by
  have hr := Complex.continuous_re.measurable
  have hi := Complex.continuous_im.measurable
  exact ((measurableSet_le measurable_const hr).inter
    (measurableSet_lt hr measurable_const)).inter
    ((measurableSet_le measurable_const hi).inter (measurableSet_lt hi measurable_const))

lemma measurable_part {E : Set ℂ} (hE : MeasurableSet E) : MeasurableSet (b.part E) :=
  b.measurable_region.inter hE

lemma inSquare {z : ℂ} (hz : z ∈ b.region) : InSquare z b.o b.side :=
  ⟨⟨hz.1.1,hz.1.2.le⟩,hz.2.1,hz.2.2.le⟩

lemma corner : b.o ∈ b.region :=
  ⟨⟨le_rfl,lt_add_of_pos_right _ b.side_pos⟩,le_rfl,lt_add_of_pos_right _ b.side_pos⟩

lemma diameter {z w : ℂ} (hz : z ∈ b.region) (hw : w ∈ b.region) :
    ‖z-w‖ ≤ Real.sqrt 2 * b.side := by
  have hp := b.side_pos
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := b.inSquare hz
  obtain ⟨⟨k₁,k₂⟩,k₃,k₄⟩ := b.inSquare hw
  have p : |z.re-w.re| ≤ b.side := abs_le.mpr ⟨by linarith,by linarith⟩
  have q : |z.im-w.im| ≤ b.side := abs_le.mpr ⟨by linarith,by linarith⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,mul_pow,
    Real.sq_sqrt (by norm_num)]
  nlinarith [sq_le_sq.mpr (p.trans (le_abs_self _)),sq_le_sq.mpr (q.trans (le_abs_self _))]

lemma diam {z : ℂ} (hz : z ∈ b.region) : ‖z-b.o‖ ≤ Real.sqrt 2 * b.side :=
  b.diameter hz b.corner

lemma c_pos : 0 < b.c := by
  have hp := b.side_pos
  change (0:ℝ) < Real.pi / b.side^2
  positivity

lemma normalization_eq : (b.c : ℝ) * b.side^2 = Real.pi := by
  have hp := b.side_pos
  change (Real.pi / b.side^2) * b.side^2 = Real.pi
  exact div_mul_cancel₀ _ (by positivity)

lemma normalization : (b.c : ℝ) * b.side^2 ≤ 4 := by
  rw [b.normalization_eq]
  exact Real.pi_lt_four.le

lemma μ_univ (E : Set ℂ) :
    b.μ E univ = (b.c : ℝ≥0∞) * Gaussian.area (b.part E) := by
  rw [μ,ScalarDefect.Cells.μ,smul_apply,Measure.restrict_apply_univ]
  rfl

lemma volume_exact (b : Box) : volume b.region = ENNReal.ofReal (b.side^2) := by
  let S := Ico b.o.re (b.o.re + b.side) ×ˢ Ico b.o.im (b.o.im + b.side)
  have hS : MeasurableSet S := measurableSet_Ico.prod measurableSet_Ico
  have h : volume b.region = volume S := by
    rw [← Complex.volume_preserving_equiv_real_prod.map_eq,
      Measure.map_apply Complex.measurableEquivRealProd.measurable hS]
    rfl
  rw [h,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,
    add_sub_cancel_left,add_sub_cancel_left,ENNReal.ofReal_pow b.side_pos.le,sq]

lemma area_exact (b : Box) : Gaussian.area b.region = ENNReal.ofReal (b.side^2 / Real.pi) := by
  rw [Gaussian.area,smul_apply,smul_eq_mul,b.volume_exact,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma exact_cap (b : Box) (E : Set ℂ) :
    ScalarDefect.Cells.μ (⟨Real.pi / b.side^2, by positivity⟩)
      (b.part E) Set.univ ≤ 1 := by
  change b.μ E univ ≤ 1
  rw [b.μ_univ]
  have h : Gaussian.area (b.part E) ≤ ENNReal.ofReal (b.side^2 / Real.pi) :=
    (measure_mono (inter_subset_left (s := b.region) (t := E))).trans_eq b.area_exact
  let c : ℝ≥0 := ⟨Real.pi / b.side^2, by positivity⟩
  change (c : ℝ≥0∞) * _ ≤ _
  rw [ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal (Real.pi / b.side^2) * _ ≤ _
  refine (mul_le_mul_of_nonneg_left h zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hp := b.side_pos
  rw [show Real.pi / b.side^2 * (b.side^2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero],
    ENNReal.ofReal_one]

lemma cap (E : Set ℂ) : b.μ E univ ≤ 1 := b.exact_cap E

private def atIndex (n : ℕ) (i : ℤ × ℤ) : Box :=
  ⟨⟨i.1 * rad n,i.2 * rad n⟩,n⟩

private lemma coordinate (a : ℝ) (n : ℕ) :
    let i : ℤ := ⌊a / rad n⌋
    (i : ℝ) * rad n ≤ a ∧ a < (i : ℝ) * rad n + rad n := by
  have hp := rad_pos n
  refine ⟨(le_div_iff₀ hp).mp (Int.floor_le _),?_⟩
  simpa only [add_mul,one_mul] using (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (a/rad n))

private lemma countable_cover (E : Set ℂ) (n : ℕ) :
    E ⊆ ⋃ i : ℤ × ℤ, (atIndex n i).part E := by
  intro z hz
  exact mem_iUnion.mpr ⟨(⌊z.re/rad n⌋,⌊z.im/rad n⌋),
    ⟨coordinate z.re n,coordinate z.im n⟩,hz⟩

lemma mass_pos {E : Set ℂ} (hp : 0 < Gaussian.area (b.part E)) : 0 < (b.μ E).real univ := by
  apply ENNReal.toReal_pos _ ((b.cap E).trans_lt ENNReal.one_lt_top).ne
  rw [b.μ_univ]
  exact mul_ne_zero (ENNReal.coe_pos.mpr b.c_pos).ne' hp.ne'

theorem exists_pos {E : Set ℂ} (hE : 0 < Gaussian.area E) (n : ℕ) :
    ∃ b : Box, b.n = n ∧ 0 < (b.μ E).real univ := by
  by_contra! h
  have h0 (i : ℤ × ℤ) : Gaussian.area ((atIndex n i).part E) = 0 := by
    by_contra hne
    have hp := (atIndex n i).mass_pos (pos_of_ne_zero hne)
    exact (not_lt.mpr (h _ rfl)) hp
  exact hE.ne' (measure_mono_null (countable_cover E n) (measure_iUnion_null h0))

end Box

end Hyponormal.Tiles
