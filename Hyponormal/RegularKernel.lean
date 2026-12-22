module

public import Hyponormal.AcrossPlane
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-!
# Compactly supported tests from the four-dimensional Newton kernel

Inside q ≤ s the singular kernel q⁻¹ is replaced by its quadratic Taylor
polynomial at s. Its negative Laplacian is a positive radial tent function.
The difference of two such regularizations has compact support.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal ContDiff
namespace Hyponormal.Riesz
open AcrossPlane
abbrev P := ℂ × ℂ
def q (x y : P) := ‖x.1-y.1‖^2 + ‖x.2-y.2‖^2
def F (s z : ℝ) : ℝ := if z ≤ s then (3*s^2-3*s*z+z^2)/s^3 else 1/z
def G (s z : ℝ) : ℝ := 24 * max (s-z) 0 / s^3

lemma q_nonneg (x y : P) : 0 ≤ q x y := by unfold q; positivity

lemma q_continuous (x : P) : Continuous (q x) := by unfold q; fun_prop

lemma G_continuous (s : ℝ) : Continuous (G s) := by unfold G; fun_prop

lemma dist_sq_le_q (x y : P) : dist x y ^ 2 ≤ q x y := by
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm,q]
  rcases le_total ‖x.1-y.1‖ ‖x.2-y.2‖ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)

lemma F_continuous {s : ℝ} (hs : 0 < s) : Continuous (F s) := by
  refine continuous_if_le (f := fun z : ℝ => z) (g := fun _ => s)
    (f' := fun z => (3*s^2-3*s*z+z^2)/s^3) (g' := fun z => 1/z)
    continuous_id continuous_const (by fun_prop) ?_ ?_
  · exact continuousOn_const.div continuousOn_id (fun _ hz => (hs.trans_le hz).ne')
  · rintro _ rfl
    field_simp
    ring

private lemma join_deriv {s : ℝ} {f g a b : ℝ → ℝ}
    (h₁ : f s = g s) (h₂ : a s = b s)
    (hf : ∀ z, HasDerivAt f (a z) z) (hg : ∀ z, s ≤ z → HasDerivAt g (b z) z)
    (z : ℝ) : HasDerivAt (fun z => if z ≤ s then f z else g z)
      (if z ≤ s then a z else b z) z := by
  rcases lt_trichotomy z s with h|rfl|h
  · rw [ite_eq_left h.le]
    exact (hf z).congr_of_eventuallyEq ((gt_mem_nhds h).mono fun _ hy => ite_eq_left hy.le)
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ioi (a := z)]
    apply HasDerivWithinAt.union
    · exact (hf z).hasDerivWithinAt.congr (fun _ hy => ite_eq_left hy) (ite_eq_left le_rfl)
    · rw [h₂]
      exact (hg z le_rfl).hasDerivWithinAt.congr (fun _ hy => ite_eq_right (not_le.mpr hy))
        ((ite_eq_left le_rfl).trans h₁)
  · rw [ite_eq_right (not_le.mpr h)]
    exact (hg z h.le).congr_of_eventuallyEq
      ((lt_mem_nhds h).mono fun _ hy => ite_eq_right (not_le.mpr hy))

private def slopeF (s z : ℝ) : ℝ := if z ≤ s then (-3*s+2*z)/s^3 else -1/z^2
private def curvF (s z : ℝ) : ℝ := if z ≤ s then 2/s^3 else 2/z^3

private lemma slope_deriv {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (F s) (slopeF s z) z := by
  refine join_deriv (s := s) (f := fun t => (3*s^2-3*s*t+t^2)/s^3)
      (g := fun t => 1/t) (a := fun t => (-3*s+2*t)/s^3) (b := fun t => -1/t^2) ?_ ?_ ?_ ?_ z
  · field_simp
    ring
  · field_simp
    ring
  · intro t
    convert ((((hasDerivAt_id' t).const_mul (3*s)).const_sub (3*s^2)).add
      ((hasDerivAt_id' t).pow 2)).div_const (s^3) using 1
    ring
  · intro t ht
    convert (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) (hs.trans_le ht).ne' using 1
    ring

private lemma curv_deriv {s : ℝ} (hs : 0 < s) (z : ℝ) :
    HasDerivAt (slopeF s) (curvF s z) z := by
  refine join_deriv (s := s) (f := fun t => (-3*s+2*t)/s^3)
      (g := fun t => -1/t^2) (a := fun _ => 2/s^3) (b := fun t => 2/t^3) ?_ ?_ ?_ ?_ z
  · field_simp
    ring
  · rfl
  · intro t
    convert (((hasDerivAt_id' t).const_mul 2).const_add (-3*s)).div_const (s^3) using 1
    ring
  · intro t ht
    have ht' := hs.trans_le ht
    convert (hasDerivAt_const t (-1:ℝ)).div ((hasDerivAt_id' t).pow 2)
      (sq_pos_of_pos ht').ne' using 1
    simp only [Pi.pow_apply]
    field_simp
    ring

private lemma curv_cont {s : ℝ} (hs : 0 < s) : Continuous (curvF s) := by
  refine continuous_if_le (f := fun z : ℝ => z) (g := fun _ => s)
    (f' := fun _ => 2/s^3) (g' := fun z => 2/z^3)
    continuous_id continuous_const continuousOn_const ?_ ?_
  · exact continuousOn_const.div (continuousOn_id.pow 3) (fun _ hz =>
      (pow_pos (hs.trans_le hz) 3).ne')
  · rintro _ rfl
    rfl

lemma F_C2 {s : ℝ} (hs : 0 < s) : ContDiff ℝ 2 (F s) := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv,
    show deriv (F s) = slopeF s from funext fun z => (slope_deriv hs z).deriv,
    contDiff_one_iff_deriv,show deriv (slopeF s) = curvF s from funext fun z =>
      (curv_deriv hs z).deriv]
  exact ⟨fun z => (slope_deriv hs z).differentiableAt,by simp,
    fun z => (curv_deriv hs z).differentiableAt,curv_cont hs⟩

lemma q_C2 (x : P) : ContDiff ℝ 2 (q x) := by
  exact ((contDiff_const.sub contDiff_fst).norm_sq ℂ).add
    ((contDiff_const.sub contDiff_snd).norm_sq ℂ)

open Determinant.Reflection

private lemma radial_second {s : ℝ} (hs : 0 < s) (a z : ℝ) :
    PDE.Second (fun t => F s ((a+t)^2+(z-a^2))) (4*a^2*curvF s z + 2*slopeF s z) := by
  let Q (t : ℝ) := (a+t)^2+(z-a^2)
  have h₀ : Q 0 = z := by unfold Q; ring
  have hd (t : ℝ) : HasDerivAt Q (2*(a+t)) t := PDE.quad_deriv a (z-a^2) t
  refine ⟨fun t => slopeF s (Q t) * (2*(a+t)), Eventually.of_forall fun t =>
    (slope_deriv hs (Q t)).comp t (hd t),?_⟩
  convert ((curv_deriv hs (Q 0)).comp 0 (hd 0)).mul
    (((hasDerivAt_id' (0:ℝ)).const_add a).const_mul 2) using 1
  · rfl
  rw [Function.comp_apply,h₀]
  ring

private lemma radial_lap {s : ℝ} (hs : 0 < s) (z : ℝ) :
    4*z*curvF s z + 8*slopeF s z = -G s z := by
  unfold curvF slopeF G
  by_cases h : z ≤ s
  · rw [ite_eq_left h,ite_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  · have h' := lt_of_not_ge h
    have hz := hs.trans h'
    rw [ite_eq_right h,ite_eq_right h,max_eq_right (sub_nonpos.mpr h'.le)]
    field_simp
    ring

lemma F_laplacianAt {s : ℝ} (hs : 0 < s) (x y : P) :
    PDE.LaplacianAt (fun z => F s (q x z)) y (-G s (q x y)) := by
  let a := (y.1 - x.1).re
  let b := (y.1 - x.1).im
  let c := (y.2 - x.2).re
  let d := (y.2 - x.2).im
  let z := q x y
  let H (t : ℝ) := 4*t^2*curvF s z + 2*slopeF s z
  refine ⟨H a,H b,H c,H d,?_,?_,?_,?_,?_⟩
  · convert radial_second hs a z using 1
    funext t
    simp only [Function.comp_apply]
    congr 1
    simp [z,a,PDE.line,PDE.A,q,Complex.sq_norm,Complex.normSq_apply]
    ring
  · convert radial_second hs b z using 1
    funext t
    simp only [Function.comp_apply]
    congr 1
    simp [z,b,PDE.line,PDE.B,q,Complex.sq_norm,Complex.normSq_apply]
    ring
  · convert radial_second hs c z using 1
    funext t
    simp only [Function.comp_apply]
    congr 1
    simp [z,c,PDE.line,PDE.C,q,Complex.sq_norm,Complex.normSq_apply]
    ring
  · convert radial_second hs d z using 1
    funext t
    simp only [Function.comp_apply]
    congr 1
    simp [z,d,PDE.line,PDE.D,q,Complex.sq_norm,Complex.normSq_apply]
    ring
  · have hz : a^2+b^2+c^2+d^2 = z := by
      simp [a,b,c,d,z,q,Complex.sq_norm,Complex.normSq_apply]
      ring
    refine Eq.trans ?_ (radial_lap hs z)
    unfold H
    linear_combination 4 * curvF s z * hz

lemma outside_unit {x y : P} (h : y ∉ closedBall x 1) : 1 < q x y := by
  rw [mem_closedBall,dist_comm,not_le] at h
  exact lt_of_lt_of_le (by nlinarith : 1 < dist x y ^ 2) (dist_sq_le_q x y)

lemma G_compact (x : P) {s : ℝ} (hs1 : s ≤ 1) : HasCompactSupport (fun y => G s (q x y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x 1)
  apply Function.support_subset_iff'.mpr
  intro y hy
  simp [G,max_eq_right (sub_nonpos.mpr (hs1.trans (outside_unit hy).le))]

lemma F_diff_compact (x : P) {s : ℝ} (hs1 : s ≤ 1) :
    HasCompactSupport (fun y => F s (q x y) - F 1 (q x y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x 1)
  apply Function.support_subset_iff'.mpr
  intro y hy
  simp [F,not_le.mpr (hs1.trans_lt (outside_unit hy)),not_le.mpr (outside_unit hy)]

theorem F_diff_lap (x : P) {s : ℝ} (hs : 0 < s) (y : P) :
    lap (fun y => F s (q x y) - F 1 (q x y)) y = -G s (q x y) - -G 1 (q x y) := by
  let φ (y : P) := F s (q x y) - F 1 (q x y)
  have hφ : ContDiff ℝ 2 φ :=
    ((F_C2 hs).comp (q_C2 x)).sub ((F_C2 zero_lt_one).comp (q_C2 x))
  have h₁ := (F_laplacianAt hs x y).sub (F_laplacianAt zero_lt_one x y)
  have h₂ : PDE.LaplacianAt φ y (lap φ y) :=
    PDE.laplacian_of_fderiv (Eventually.of_forall (hφ.differentiable (by norm_num)))
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
  apply le_antisymm
  · apply sub_nonneg.mp
    apply (h₁.sub h₂).nonneg
    exact Eventually.of_forall fun z => by simp [φ]
  · apply sub_nonneg.mp
    apply (h₂.sub h₁).nonneg
    exact Eventually.of_forall fun z => by simp [φ]

theorem test_identity {μ : Measure P} [IsLocallyFiniteMeasure μ] {u : P → ℝ}
    (hu : LocallyIntegrable u)
    (hμ : ∀ φ : P → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ y, φ y ∂μ) = -(∫ y, u y * AcrossPlane.lap φ y))
    (x : P) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    (∫ y, F s (q x y) - F 1 (q x y) ∂μ) =
      (∫ y, u y * G s (q x y)) - (∫ y, u y * G 1 (q x y)) := by
  have hφ : ContDiff ℝ 2 (fun y => F s (q x y) - F 1 (q x y)) :=
    ((F_C2 hs).comp (q_C2 x)).sub ((F_C2 zero_lt_one).comp (q_C2 x))
  have hg (t : ℝ) (ht : t ≤ 1) : Integrable fun y => u y * G t (q x y) :=
    hu.integrable_smul_right_of_hasCompactSupport
      ((G_continuous t).comp (q_continuous x)) (G_compact x ht)
  rw [hμ _ hφ (F_diff_compact x hs1), ← integral_neg, ← integral_sub (hg s hs1) (hg 1 le_rfl)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [F_diff_lap x hs]; ring

end Hyponormal.Riesz
