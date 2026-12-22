module

public import Hyponormal.Annulus
public import Hyponormal.SlowSet
public import Hyponormal.Tests
public import Hyponormal.Spectrum

@[expose] public section

open MeasureTheory Metric Filter Set Topology ContinuousLinearMap
open scoped ENNReal
noncomputable section
namespace Hyponormal.Cutoff
open Tests Selection.Stopping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! Two separated neighborhoods in the complement of a compact annulus.
We work in C(K), so the multiplier inverse can be given explicitly. -/
variable {K : Set ℂ}
def coord (K : Set ℂ) : C(K,ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
def areaK (K : Set ℂ) : Measure K := Gaussian.area.comap Subtype.val

lemma finite (hK : MeasurableSet K) (hf : Gaussian.area K < ∞) : IsFiniteMeasure (areaK K) := by
  constructor
  rw [areaK,(MeasurableEmbedding.subtypeVal hK).comap_apply, image_univ, Subtype.range_coe]
  exact hf

section
variable [CompactSpace K]

lemma unit {w : ℂ} (hw : w ∉ K) :
    IsUnit (w • (1 : C(K,ℂ) →L[ℂ] C(K,ℂ)) - mulCoord (coord K)) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have hneq (a : K) : w - a.val ≠ 0 := sub_ne_zero.mpr fun he => hw (he.symm ▸ a.property)
  have hval (g : C(K,ℂ)) (a : K) :
      ((w • (1 : C(K,ℂ) →L[ℂ] C(K,ℂ)) - mulCoord (coord K)) g) a =
      (w-a.val) * g a := by
    change w * g a - a.val * g a = _
    rw [sub_mul]
  constructor
  · intro f g hfg
    ext a
    have h := DFunLike.congr_fun hfg a
    rw [hval,hval] at h
    exact mul_left_cancel₀ (hneq a) h
  · intro f
    let g : C(K,ℂ) := ⟨fun a => f a / (w-a.val),
      f.continuous.div (continuous_const.sub continuous_subtypeVal) hneq⟩
    refine ⟨g,?_⟩
    ext a
    rw [hval]
    exact mul_div_cancel₀ _ (hneq a)

def test (K : Set ℂ) (q : ℂ) : C(K,ℂ) :=
  ⟨fun a => (a.val-q) / (Gaussian.area.real K : ℂ),
    (continuous_subtypeVal.sub continuous_const).div_const _⟩

lemma mass_test [IsFiniteMeasure (areaK K)] (hm : MeasurableSet K)
    (q : ℂ) {w : ℂ} (hw : w ∉ K) :
    mass (areaK K) (cutKernel (mulCoord (coord K)) (test K q) w) =
      (∫ z in K, (z-q)/(w-z) ∂Gaussian.area) / (Gaussian.area.real K : ℂ) := by
  let g := cutKernel (mulCoord (coord K)) (test K q) w
  have hv (a : K) : g a = (a.val-q)/(w-a.val) / (Gaussian.area.real K : ℂ) := by
    have h := DFunLike.congr_fun (cutKernel_eq (mulCoord (coord K)) (test K q) w (unit hw)) a
    change w * g a - a.val * g a = (a.val-q) / (Gaussian.area.real K : ℂ) at h
    rw [← sub_mul] at h
    rw [div_right_comm,eq_div_iff (show w - a.val ≠ 0 from
      sub_ne_zero.mpr fun e => hw (e.symm ▸ a.property)), mul_comm]
    exact h
  rw [mass_eq]
  change (∫ a, g a ∂areaK K) = _
  simp_rw [hv]
  rw [integral_div, areaK, integral_subtype_comap hm (fun z => (z-q)/(w-z))]

omit [CompactSpace K] in
lemma subtype_bound {T : H →L[ℂ] H} {t : ℝ} (ht : 0 < t) (hK : MeasurableSet K)
    (hb : Average.SquareBound Gaussian.area (A T) ht) :
    Average.SquareBound (areaK K) (fun a => A T (coord K a)) ht := by
  have hm : MeasurePreserving (Subtype.val : K → ℂ) (areaK K) (Gaussian.area.restrict K) := by
    refine ⟨measurable_subtypeVal,?_⟩
    rw [areaK, (MeasurableEmbedding.subtypeVal hK).map_comap, Subtype.range_coe]
  intro g
  obtain ⟨hi,he⟩ := Gaussian.restrict_square_bound (A T) ht hb K g
  refine ⟨hi.comp_measurePreserving hm, ?_⟩
  change (∫ a : K, ‖Correction.resolvent (A T a.val) ht g‖^2
    ∂Gaussian.area.comap Subtype.val) ≤ _
  rw [integral_subtype_comap hK (fun z => ‖Correction.resolvent (A T z) ht g‖^2)]
  exact he

end

lemma err_integrable {T : H →L[ℂ] H} {ξ : H} {q : ℂ} {R : ℝ}
    (hR : 0 < R) (n : ℕ) :
    Integrable (fun a => Correction.err (A T a) (rad_pos n) ξ ^ 2)
      (Gaussian.area.restrict (closedBall q R)) := by
  have : IsFiniteMeasure (Gaussian.area.restrict (closedBall q R)) :=
    isFiniteMeasure_restrict.mpr ((Plane.area_ball q R hR.le).trans_lt ENNReal.ofReal_lt_top).ne
  have hm : Continuous (fun a => Correction.err (A T a) (rad_pos n) ξ ^ 2) := by
    have h : Continuous (fun a => weight T ξ n a - rad n ^ 2) :=
      (weight_continuous T ξ n).sub continuous_const
    simpa only [Oscillation.weight_eq_b,Correction.b,add_sub_cancel_left] using h
  refine (integrable_const (‖ξ‖^2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Correction.err_nonneg _ _ _) (Correction.err_le_norm _ _ _) 2


def PlanarBound (T : H →L[ℂ] H) : Prop :=
  ∀ n : ℕ, Average.SquareBound Gaussian.area (A T) (rad_pos n)

lemma mass_pos {q : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    0 < Gaussian.area.real (closedBall q R \ ball q r) := by
  have hR := hr.trans hrR
  have hfin := (Plane.area_ball q R hR.le).trans_lt ENNReal.ofReal_lt_top
  have hsub : ball q r ⊆ closedBall q R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)
  have hsmall : Gaussian.area.real (ball q r) ≤ r^2 := by
    apply (measureReal_mono ball_subset_closedBall
      ((Plane.area_ball q r hr.le).trans_lt ENNReal.ofReal_lt_top).ne).trans
    rw [measureReal_def,Plane.area_ball q r hr.le,ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [measureReal_sdiff hsub isOpen_ball.measurableSet hfin.ne, measureReal_def,
    Plane.area_ball q R hR.le,ENNReal.toReal_ofReal (sq_nonneg _)]
  nlinarith

theorem cost_le {T : H →L[ℂ] H} {ξ : H} {q : ℂ} {R : ℝ} (hR : 0 < R)
    [CompactSpace K] [IsFiniteMeasure (areaK K)]
    (hm : MeasurableSet K) (hs : K ⊆ closedBall q R) (n : ℕ) :
    cost (areaK K) T ξ (coord K) (Correction.radius_pos zero_lt_one n) ≤
    Real.sqrt (∫ a in closedBall q R, Correction.err (A T a) (rad_pos n) ξ ^ 2 ∂Gaussian.area) := by
  have eq : Correction.radius 1 n = rad n := one_mul _
  unfold cost
  simp only [eq]
  change Real.sqrt (∫ a : K, Correction.err (A T a.val) (rad_pos n) ξ ^ 2
    ∂Gaussian.area.comap Subtype.val) ≤ _
  rw [integral_subtype_comap hm (fun a => Correction.err (A T a) (rad_pos n) ξ ^ 2)]
  apply Real.sqrt_le_sqrt
  exact integral_mono_measure (Measure.restrict_mono hs le_rfl)
    (Eventually.of_forall (fun _ => sq_nonneg _)) (err_integrable hR n)

theorem from_annulus
    {T : H →L[ℂ] H} (ht : IsHyponormal T) (htr : Transitive T)
    (hn : ∀ a : ℂ, A T a ≠ 0) {ξ : H} (hξ : ξ ≠ 0) (hb : PlanarBound T)
    {q w : ℂ} (hq : q ∈ spectrum ℂ T) (hw : w ∈ spectrum ℂ T)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R < ‖w-q‖)
    (ho : ∀ z : ℂ, R < ‖z-q‖ →
      (∫ a in closedBall q R \ ball q r, (a-q)/(z-a) ∂Gaussian.area) = 0)
    (hi : ∀ z : ℂ, ‖z-q‖ < r →
      (∫ a in closedBall q R \ ball q r, (a-q)/(z-a) ∂Gaussian.area) =
        -(Gaussian.area.real (closedBall q R \ ball q r) : ℂ)) :
    Plane.Diverges T ξ q R := by
  let K := closedBall q R \ ball q r
  have hc : IsCompact K := (isCompact_closedBall q R).diff isOpen_ball
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hm := hc.measurableSet
  have : IsFiniteMeasure (areaK K) :=
    finite hm ((measure_mono sdiff_subset).trans_lt
      ((Plane.area_ball q R (hr.trans hrR).le).trans_lt ENNReal.ofReal_lt_top))
  have harea : (Gaussian.area.real K : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mass_pos hr hrR).ne'
  have hg (n : ℕ) : Average.SquareBound (areaK K) (fun a => A T (coord K a))
      (Correction.radius_pos zero_lt_one n) := by
    simp only [show Correction.radius 1 n = rad n from one_mul _]
    exact subtype_bound (rad_pos n) hm (hb n)
  have h₀ : 0 < (‖w-q‖-R)/2 := by linarith
  have h₁ := half_pos hr
  have out (z : ℂ) (hz : z ∈ closedBall w ((‖w-q‖-R)/2)) : R < ‖z-q‖ ∧ z ∉ K := by
    rw [mem_closedBall] at hz
    have h : R < ‖z-q‖ := by
      rw [← dist_eq_norm] at hR ⊢
      rw [← dist_eq_norm] at hz
      linarith [dist_triangle w z q, dist_comm z w]
    exact ⟨h,fun hK => (not_le.mpr h) (by rw [← dist_eq_norm]; exact hK.1)⟩
  have inn (z : ℂ) (hz : z ∈ closedBall q (r/2)) : ‖z-q‖ < r ∧ z ∉ K := by
    have h : dist z q < r := lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)
    exact ⟨by rwa [← dist_eq_norm],fun hK => hK.2 (mem_ball.mpr h)⟩
  intro hs
  apply integral_divergence (areaK K) T ξ (coord K) ht htr hξ zero_lt_one hg
    (test K q) hw hq (hn w) (hn q) h₀ h₁
    (fun z hz => unit (out z hz).2) (fun z hz => unit (inn z hz).2)
  · intro z hz
    rw [mass_test hm q (out z hz).2,ho z (out z hz).1,zero_div]
  · intro z hz
    rw [mass_test hm q (inn z hz).2,hi z (inn z hz).1,neg_div,div_self harea]
  · exact Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _)
      (cost_le (hr.trans hrR) hm sdiff_subset) hs

/-- The three analytic test inputs of Tests.integral_divergence are
constructed. Only the square-resolvent bound (3.3) is used. -/
theorem separated {T : H →L[ℂ] H} (ht : IsHyponormal T) (htr : Transitive T)
    (hn : ∀ a : ℂ, A T a ≠ 0) {ξ : H} (hξ : ξ ≠ 0) (hb : PlanarBound T)
    {q w : ℂ} (hq : q ∈ spectrum ℂ T) (hw : w ∈ spectrum ℂ T)
    {R : ℝ} (hR : 0 < R) (hsep : R < ‖w-q‖) :
    Plane.Diverges T ξ q R :=
  from_annulus ht htr hn hξ hb hq hw (half_pos hR) (by linarith) hsep
    (fun _ hz => Annulus.outer (half_pos hR) (by linarith) hz)
    (fun _ hz => Annulus.inner (half_pos hR) (by linarith) hz)

/-- Proposition 3.3 (indexing from zero adds only a single finite term).
It suffices to know the planar bound at the dyadic radii. -/
theorem proposition_3_3 {T : H →L[ℂ] H} (ht : IsHyponormal T) (htr : Transitive T)
    (hn : ∀ a : ℂ, A T a ≠ 0) {ξ : H} (hξ : ξ ≠ 0) (hb : PlanarBound T)
    {p q : ℂ} {R : ℝ} (hq : q ∈ spectrum ℂ T) (hq' : q ∈ ball p R) :
    ¬ Summable (fun n => Real.sqrt (∫ a in ball p R,
      Correction.err (A T a) (rad_pos n) ξ ^ 2 ∂Gaussian.area)) := by
  have : Nontrivial H := ⟨ξ,0,hξ⟩
  obtain ⟨w,hw,he⟩ := ht.furthest q
  have hp : 0 < ‖w-q‖ := by rw [norm_sub_rev,he]; exact norm_pos_iff.mpr (hn q)
  rw [mem_ball] at hq'
  let d := min (R-dist q p) ‖w-q‖ / 2
  have hd : 0 < d := half_pos (lt_min (sub_pos.mpr hq') hp)
  have hs : d < ‖w-q‖ := by unfold d; linarith [min_le_right (R-dist q p) ‖w-q‖]
  have hsub : closedBall q d ⊆ ball p R := by
    intro a ha
    rw [mem_closedBall] at ha
    rw [mem_ball]
    unfold d at ha
    linarith [dist_triangle a q p,min_le_left (R-dist q p) ‖w-q‖]
  intro h
  apply separated ht htr hn hξ hb hq hw hd hs
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun n => ?_) h
  exact Real.sqrt_le_sqrt (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
    (Eventually.of_forall (fun _ => sq_nonneg _))
    ((err_integrable (dist_nonneg.trans_lt hq') n).mono_measure
      (Measure.restrict_mono ball_subset_closedBall le_rfl)))
end Hyponormal.Cutoff
