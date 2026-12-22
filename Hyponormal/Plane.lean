module

public import Hyponormal.RieszAverages
public import Hyponormal.Gaussian
public import Hyponormal.Oscillation
public import Hyponormal.Selection
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Hyponormal.Plane
abbrev X := WithLp 2 (ℂ × ℂ)

/-! Real four-dimensional ambient space and the normalized plane of §5. -/

instance : MeasurableSpace X := borel X
instance : BorelSpace X := ⟨rfl⟩

def pt (a w : ℂ) : X := (WithLp.equiv _ _).symm (a,w)
def axis (a : ℂ) := pt a 0

lemma dim : Module.finrank ℝ X = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex]

lemma dist_sq (p q : X) :
    dist p q ^ 2 = ‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  rfl

lemma isom : Isometry axis := by
  apply Isometry.of_dist_eq
  intro a b
  have h := dist_sq (axis a) (axis b)
  change dist (axis a) (axis b)^2 = ‖a-b‖^2 + ‖(0:ℂ)-0‖^2 at h
  rw [sub_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero, ← dist_eq_norm] at h
  nlinarith [dist_nonneg (x := axis a) (y := axis b), dist_nonneg (x := a) (y := b)]

lemma cfst : Continuous (fun a : X => a.fst) :=
  continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).continuous

lemma csnd : Continuous (fun a : X => a.snd) :=
  continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).continuous

def σ : Measure X := Gaussian.area.map axis
def V : ℝ := (volume : Measure X).real (ball 0 1)

lemma vol_pos : 0 < V :=
  ENNReal.toReal_pos (measure_ball_pos volume (0:X) zero_lt_one).ne'
    (measure_ball_lt_top.ne)

lemma vol_ball (z : X) (t : ℝ) (ht : 0 < t) :
    volume (closedBall z t) < ∞ ∧ volume.real (closedBall z t) = V * t^4 := by
  refine ⟨(isCompact_closedBall z t).measure_lt_top,?_⟩
  rw [Measure.addHaar_real_closedBall volume z ht.le, dim, mul_comm]
  rfl

lemma plane_ball (a : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    σ (closedBall (axis a) t) = ENNReal.ofReal (t^2) := by
  rw [σ, Measure.map_apply isom.continuous.measurable isClosed_closedBall.measurableSet,
    isom.preimage_closedBall, Gaussian.area, smul_apply, smul_eq_mul,
    Complex.volume_closedBall, ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_pow ht]
  have hp := Real.pi_pos
  change ENNReal.ofReal (1 / Real.pi) * (ENNReal.ofReal (t^2) * ENNReal.ofReal Real.pi) = _
  rw [← ENNReal.ofReal_mul (sq_nonneg t), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

instance : IsLocallyFiniteMeasure σ := by
  refine ⟨fun x => ?_⟩
  let t := dist x (axis 0) + 1
  have hp : 0 ≤ t := by unfold t; positivity
  exact ⟨closedBall (axis 0) t, closedBall_mem_nhds_of_mem (by
    rw [mem_ball]; unfold t; linarith), (plane_ball 0 t hp).trans_lt ENNReal.ofReal_lt_top⟩

lemma on_axis : ∀ᵐ p ∂σ, p ∈ Set.range axis := by
  exact (ae_map_iff isom.continuous.measurable.aemeasurable
    isom.isClosedEmbedding.isClosed_range.measurableSet).mpr
    (Eventually.of_forall fun a => ⟨a,rfl⟩)

lemma area_ae : ∀ᵐ p ∂σ, ∀ t : ℝ, 0 < t → σ.real (closedBall p t) = t^2 := by
  filter_upwards [on_axis] with p hp
  obtain ⟨a,rfl⟩ := hp
  intro t ht
  rw [measureReal_def, plane_ball a t ht.le, ENNReal.toReal_ofReal (sq_nonneg t)]

/-- Move transversally by adding r² to the squared second radius.
On the plane this is exactly (a,0) ↦ (a,r). The extension is convenient
for applying estimates to a four-dimensional neighbourhood of the disk. -/
def liftW (w : ℂ) (r : ℝ) : ℂ :=
  if w = 0 then (r : ℂ) else (Real.sqrt (‖w‖^2+r^2) / ‖w‖) • w

def lift (p : X) (r : ℝ) : X := pt p.fst (liftW p.snd r)

lemma lift_sq (w : ℂ) (r : ℝ) : ‖liftW w r‖ ^ 2 = ‖w‖ ^ 2 + r ^ 2 := by
  by_cases h : w = 0
  · simp [liftW,h]
  have hw := norm_pos_iff.mpr h
  rw [liftW, ite_eq_right h, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hw.ne',Real.sq_sqrt (by positivity)]

lemma lift_le (p : X) (r : ℝ) (hr : 0 < r) : dist (lift p r) p ≤ r := by
  apply le_of_sq_le_sq _ hr.le
  rw [dist_sq]
  change ‖p.fst-p.fst‖^2 + ‖liftW p.snd r - p.snd‖^2 ≤ _
  rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  by_cases h : p.snd = 0
  · simp [h,liftW]
  have hw := norm_pos_iff.mpr h
  have hsq : ‖p.snd‖ ≤ Real.sqrt (‖p.snd‖^2+r^2) :=
    (Real.le_sqrt hw.le (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg r))
  have hs := sub_nonneg.mpr ((one_le_div hw).mpr hsq)
  have sub1 (t : ℝ) : t • p.snd - p.snd = (t-1) • p.snd := by rw [sub_smul,one_smul]
  rw [liftW, ite_eq_right h, sub1, norm_smul,
    Real.norm_of_nonneg hs, sub_mul, one_mul, div_mul_cancel₀ _ hw.ne']
  nlinarith [Real.sq_sqrt (show 0 ≤ ‖p.snd‖ ^ 2 + r ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hsq hw.le]

lemma pythagoras (a : ℂ) (p : X) (r : ℝ) :
    dist (axis a) (lift p r)^2 = dist (axis a) p^2 + r^2 := by
  rw [dist_sq,dist_sq]
  change ‖a-p.fst‖^2 + ‖(0:ℂ)-liftW p.snd r‖^2 =
    ‖a-p.fst‖^2 + ‖(0:ℂ)-p.snd‖^2 + r^2
  rw [zero_sub, zero_sub, norm_neg, norm_neg, lift_sq, add_assoc]

lemma lift_axis (a : ℂ) (r : ℝ) : lift (axis a) r = pt a r := by
  change pt a (liftW 0 r) = _
  simp [liftW]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : H →L[ℂ] H) (ξ : H)

/-- At points on the plane the value is immaterial for the representation
a.e. with respect to four-dimensional volume. -/
def U (p : X) : ℝ := if h : 0 < ‖p.snd‖ then
    -Real.log (Correction.b (A T p.fst) h ξ) else 0

lemma oscillation (p : X) (r : ℝ) (hr : 0 < r) (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1/2)
    (y : X) (hy : y ∈ closedBall (lift p r) (κ*r)) :
    |U T ξ y - U T ξ (lift p r)| ≤ -4 * Real.log (1-κ) := by
  have hr' : r ≤ ‖(lift p r).snd‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    change r^2 ≤ ‖liftW p.snd r‖^2
    rw [lift_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h1 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hy) 2
  rw [dist_sq] at h1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le y.snd (lift p r).snd) 2
  rw [sq_abs] at h2
  have hy' : 0 < ‖y.snd‖ := by
    have h3 : ‖(lift p r).snd‖ - ‖y.snd‖ ≤ κ*r := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sub_sq_comm]
      exact h2.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans h1)
    nlinarith
  rw [U, dite_eq_left hy', U, dite_eq_left (hr.trans_le hr')]
  exact Oscillation.log_b_bound T ξ (hr.trans_le hr') hy' hk.le (by linarith)
    (((add_le_add le_rfl h2).trans h1).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hr' hk.le) 2))

lemma dyadic (a : ℂ) (n : ℕ) :
    U T ξ (lift (axis a) (Potential.radius n)) =
      -Real.log (Selection.Stopping.weight T ξ n a) := by
  rw [lift_axis, U, Oscillation.weight_eq_b]
  have he : ‖(pt a (Potential.radius n)).snd‖ = Selection.Stopping.rad n :=
    show ‖(Potential.radius n : ℂ)‖ = Potential.radius n from by
      rw [Complex.norm_real, Real.norm_of_nonneg (Potential.radius_pos n).le]
  simp only [he, dite_eq_left, Selection.Stopping.rad_pos]
  rfl

end Hyponormal.Plane
