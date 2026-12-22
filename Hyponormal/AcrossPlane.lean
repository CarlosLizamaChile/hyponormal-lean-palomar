module

public import Hyponormal.Oscillation
public import Hyponormal.ReflectionPDE
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


/-!
# Extension across the plane in §5

Lebesgue measure on ℂ × ℂ is the product of the two unnormalized planar
Lebesgue measures. The integrable singularity and annular error are treated
directly on this product. The input to the extension theorem is the
cutoff inequality after integration by parts away from w = 0.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ENNReal NNReal
namespace Hyponormal.AcrossPlane
open Correction Oscillation

local notation "X" => ℂ × ℂ

/-- Positive part of the logarithmic upper bound. -/
def peak (x : X) : ℝ := max 0 (-Real.log (‖x.2‖^2))

lemma peak_measurable : Measurable peak := by
  unfold peak
  fun_prop

lemma tube_measure (K : Set ℂ) (r : ℝ) :
    volume (K ×ˢ closedBall (0:ℂ) r) = volume K * (ENNReal.ofReal r ^ 2 * NNReal.pi) := by
  rw [Measure.volume_eq_prod,Measure.prod_prod,Complex.volume_closedBall]

lemma tube_volume (K : Set ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (K ×ˢ closedBall (0:ℂ) r) = volume.real K * (r ^ 2 * Real.pi) := by
  rw [measureReal_def,tube_measure, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.coe_toReal, NNReal.coe_real_pi,
    measureReal_def]

/-- The entire singular profile is integrable on the infinite cylinder
over a set of finite planar area. The distribution of peak has an
exponentially decreasing tail. -/
theorem peak_integrable {K : Set ℂ} (hm : MeasurableSet K) (hf : volume K ≠ ∞) :
    IntegrableOn peak (K ×ˢ (univ : Set ℂ)) := by
  let μ := (volume : Measure X).restrict (K ×ˢ (univ : Set ℂ))
  have hn : 0 ≤ᵐ[μ] peak := Eventually.of_forall fun x => le_max_left _ _
  refine ⟨peak_measurable.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  rw [lintegral_eq_lintegral_meas_lt μ hn peak_measurable.aemeasurable]
  have hmaj := ((integrableOn_exp_neg_Ioi 0).mul_const Real.pi).const_mul (volume.real K)
  apply lt_of_le_of_lt _ hmaj.lintegral_lt_top
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  change μ {x : X | t < peak x} ≤ ENNReal.ofReal (volume.real K * (Real.exp (-t) * Real.pi))
  unfold μ
  rw [Measure.restrict_apply' (hm.prod MeasurableSet.univ)]
  have hs : {x : X | t < peak x} ∩ (K ×ˢ univ) ⊆
      K ×ˢ closedBall (0:ℂ) (Real.sqrt (Real.exp (-t))) := by
    intro x hx
    refine ⟨hx.2.1,?_⟩
    rw [mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (Real.exp_pos _).le]
    by_cases h : x.2 = 0
    · simpa [h] using (Real.exp_pos (-t)).le
    have hp := sq_pos_of_pos (norm_pos_iff.mpr h)
    apply (Real.log_le_iff_le_exp hp).mp
    have he := (lt_max_iff.mp (show t < max 0 (-Real.log (‖x.2‖^2)) from hx.1)).resolve_left
      (not_lt.mpr ht.le)
    linarith
  refine (measure_mono hs).trans_eq ?_
  rw [tube_measure, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal hf,
    ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
    Real.sq_sqrt (Real.exp_pos _).le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

lemma ae_off : ∀ᵐ x : X, x.2 ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null (show {x : X | ¬x.2 ≠ 0} ⊆ univ ×ˢ {0} from
    fun x hx => ⟨mem_univ _, not_not.mp hx⟩) ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : H →L[ℂ] H) (ξ : H)

/-- The actual operator potential, extended by zero on a null set. -/
def U (x : X) : ℝ :=
  if h : 0 < ‖x.2‖ then -Real.log (b (A T x.1) h ξ) else 0

lemma continuousAt_U {x : X} (hx : 0 < ‖x.2‖) : ContinuousAt (U T ξ) x := by
  let κ : X → ℝ := fun y =>
    Real.sqrt (‖y.1-x.1‖^2 + (‖y.2‖-‖x.2‖)^2) / ‖x.2‖
  have hkx : κ x = 0 := by simp [κ]
  have hc : Continuous κ := by unfold κ; fun_prop
  have ht : Tendsto κ (𝓝 x) (𝓝 0) := hkx ▸ hc.tendsto x
  have hm : Tendsto (fun y => -4 * Real.log (1-κ y)) (𝓝 x) (𝓝 0) := by
    have h : Tendsto (fun y => 1 - κ y) (𝓝 x) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
    simpa using (h.log one_ne_zero).const_mul (-4)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm
  have hp : ∀ᶠ y in 𝓝 x, 0 < ‖y.2‖ :=
    (continuous_snd.norm.tendsto x).eventually (lt_mem_nhds hx)
  filter_upwards [hp,ht.eventually (gt_mem_nhds zero_lt_one)] with y hy hky
  have hk : 0 ≤ κ y := by unfold κ; positivity
  rw [Real.norm_eq_abs,U,dite_eq_left hy,U,dite_eq_left hx]
  apply log_b_bound T ξ hx hy hk hky
  unfold κ
  rw [div_mul_cancel₀ _ hx.ne', Real.sq_sqrt (by positivity)]

theorem measurable_U : Measurable (U T ξ) := by
  let S : Set X := {x | 0 < ‖x.2‖}
  refine measurable_of_restrict_of_restrict_compl
    (show MeasurableSet S from measurableSet_lt measurable_const measurable_snd.norm) ?_ ?_
  · have h : ContinuousOn (U T ξ) S := fun _ hx =>
      (continuousAt_U T ξ hx).continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp h).measurable
  · have h : Sᶜ.domRestrict (U T ξ) = fun _ => (0:ℝ) := by
      funext y
      exact dite_eq_right (show ¬0 < ‖y.val.2‖ from y.property)
    rw [h]
    exact measurable_const

/-- Bound the absolute value on all of ℂ² using only the minimization
principle, including on compact sets with |w| greater than one. -/
theorem envelope (x : X) :
    ‖U T ξ x‖ ≤ Real.log (1 + ‖x.2‖^2 + ‖ξ‖^2) + peak x := by
  have h0 := Real.log_nonneg
    (show 1 ≤ 1 + ‖x.2‖^2 + ‖ξ‖^2 by linarith [sq_nonneg ‖x.2‖,sq_nonneg ‖ξ‖])
  have hp : 0 ≤ peak x := le_max_left _ _
  by_cases hx : 0 < ‖x.2‖
  · rw [Real.norm_eq_abs, U, dite_eq_left hx, abs_le]
    have hb := b_pos (A T x.1) hx ξ
    have hl := Real.log_le_log (sq_pos_of_pos hx) (show ‖x.2‖^2 ≤ b (A T x.1) hx ξ from
      le_add_of_nonneg_right (sq_nonneg _))
    have hu : b (A T x.1) hx ξ ≤ 1 + ‖x.2‖^2 + ‖ξ‖^2 := by
      unfold b
      exact add_le_add (le_add_of_nonneg_left zero_le_one)
        (pow_le_pow_left₀ (err_nonneg _ _ _) (err_le_norm _ _ _) 2)
    constructor
    · exact neg_le_neg ((Real.log_le_log hb hu).trans (le_add_of_nonneg_right hp))
    · exact ((neg_le_neg hl).trans (le_max_right 0 _)).trans (le_add_of_nonneg_left h0)
  · rw [U, dite_eq_right hx, norm_zero]
    exact add_nonneg h0 hp

/-- No assumption of local integrability is needed. -/
theorem U_locally_integrable : LocallyIntegrable (U T ξ) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hP := hK.image (continuous_fst : Continuous (Prod.fst : X → ℂ))
  have hp : IntegrableOn peak K :=
    (peak_integrable hP.measurableSet hP.measure_lt_top.ne).mono_set
      (fun x hx => ⟨⟨x,hx,rfl⟩,mem_univ _⟩)
  have hc : Continuous (fun x : X => Real.log (1 + ‖x.2‖^2 + ‖ξ‖^2)) := by
    apply Continuous.log (by fun_prop)
    intro x
    positivity
  exact ((hc.continuousOn.integrableOn_compact hK).add hp).mono' (measurable_U T ξ).aestronglyMeasurable
    (Eventually.of_forall (envelope T ξ))


/-! ## A fixed radial cutoff and its scaled derivative -/

lemma glue_mono : Monotone expNegInvGlue := by
  intro x y h
  rcases le_or_gt x 0 with hx|hx
  · rw [expNegInvGlue.zero_of_nonpos hx]
    exact expNegInvGlue.nonneg y
  · have hy : 0 < y := hx.trans_le h
    rw [expNegInvGlue,ite_eq_right (not_le.mpr hx),expNegInvGlue,ite_eq_right (not_le.mpr hy)]
    exact Real.exp_le_exp.mpr (neg_le_neg (by simpa only [one_div] using one_div_le_one_div_of_le hx h))

lemma transition_mono : Monotone Real.smoothTransition := by
  intro x y h
  rw [Real.smoothTransition, Real.smoothTransition,
    div_le_div_iff₀ (Real.smoothTransition.pos_denom x) (Real.smoothTransition.pos_denom y)]
  have hi := mul_le_mul (glue_mono h) (glue_mono (sub_le_sub_left h 1))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
  linarith only [hi]

lemma transition_deriv_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := by
  have hd : DifferentiableAt ℝ Real.smoothTransition x :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)) x
  apply ge_of_tendsto hd.hasDerivAt.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.le)
    (sub_nonneg.mpr (transition_mono (le_add_of_nonneg_right ht.le)))

lemma transition_support {x : ℝ} (h : deriv Real.smoothTransition x ≠ 0) : x ∈ Icc 0 1 := by
  constructor
  · by_contra! hx
    have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    exact h (by rw [e.deriv_eq,deriv_const])
  · by_contra! hx
    have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    exact h (by rw [e.deriv_eq,deriv_const])

lemma transition_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖deriv Real.smoothTransition x‖ ≤ C := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max 0 C,le_max_left _ _,fun x => ?_⟩
  by_cases hz : deriv Real.smoothTransition x = 0
  · rw [hz,norm_zero]
    exact le_max_left _ _
  exact (hC x (transition_support hz)).trans (le_max_right _ _)

def χ (δ r : ℝ) := Real.smoothTransition (r/δ - 1)
def χ' (δ r : ℝ) := deriv Real.smoothTransition (r/δ - 1) / δ

lemma χ_deriv (δ r : ℝ) : HasDerivAt (χ δ) (χ' δ r) r := by
  have hd : DifferentiableAt ℝ Real.smoothTransition (r/δ - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)) _
  have h := hd.hasDerivAt.comp r (((hasDerivAt_id' r).div_const δ).sub_const 1)
  unfold χ
  simpa only [χ',Function.comp_def,mul_one_div] using h

lemma χ'_nonneg {δ : ℝ} (hδ : 0 < δ) (r : ℝ) : 0 ≤ χ' δ r :=
  div_nonneg (transition_deriv_nonneg _) hδ.le

lemma χ'_support {δ r : ℝ} (hδ : 0 < δ) (h : χ' δ r ≠ 0) : δ ≤ r ∧ r ≤ 2 * δ := by
  have hh : deriv Real.smoothTransition (r/δ - 1) ≠ 0 := by
    intro h0
    exact h (by rw [χ',h0,zero_div])
  obtain ⟨h1,h2⟩ := transition_support hh
  have h3 : 1 ≤ r/δ := by linarith
  have h4 : r/δ ≤ 2 := by linarith
  exact ⟨by simpa using (le_div_iff₀ hδ).mp h3, (div_le_iff₀ hδ).mp h4⟩

lemma χ_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun δ => χ δ r) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hr))] with δ hδ hu
  change 0 < δ at hδ
  change δ < r/2 at hu
  have he : 2 ≤ r/δ := (le_div_iff₀ hδ).mpr (by linarith)
  exact (Real.smoothTransition.one_of_one_le (show 1 ≤ r/δ - 1 by linarith)).symm

theorem cutoff_limit {L : X → ℝ} (hL : Continuous L) (hLc : HasCompactSupport L) :
    Tendsto (fun δ => ∫ x : X, χ δ ‖x.2‖ * (U T ξ x * L x)) (𝓝[>] 0)
      (𝓝 (∫ x : X, U T ξ x * L x)) := by
  have hi : Integrable (fun x => U T ξ x * L x) :=
    (U_locally_integrable T ξ).integrable_smul_right_of_hasCompactSupport hL hLc
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖U T ξ x * L x‖)
    ?_ ?_ hi.norm ?_
  · filter_upwards with δ
    have hc : Continuous (fun x : X => χ δ ‖x.2‖) :=
      Real.smoothTransition.continuous.comp
        ((continuous_snd.norm.div_const δ).sub continuous_const)
    exact hc.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · filter_upwards with δ
    filter_upwards with x
    rw [norm_mul,χ,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  · filter_upwards [ae_off] with x hx
    simpa only [one_mul] using
      (χ_limit (norm_pos_iff.mpr hx)).mul_const (U T ξ x * L x)


/-! ## The annular error -/

def radialUnit (x : X) : X := (0, ‖x.2‖⁻¹ • x.2)

lemma radial_norm (x : X) : ‖radialUnit x‖ ≤ 1 := by
  rw [radialUnit,Prod.norm_mk,norm_zero,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine max_le zero_le_one ?_
  by_cases h : x.2 = 0
  · simp [h]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

def radialTest (φ : X → ℝ) (x : X) : ℝ := fderiv ℝ φ x (radialUnit x)

lemma radialTest_bound (φ : X → ℝ) (x : X) :
    ‖radialTest φ x‖ ≤ ‖fderiv ℝ φ x‖ :=
  ((fderiv ℝ φ x).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (radial_norm _))

def error (φ : X → ℝ) (δ : ℝ) (x : X) :=
  U T ξ x * χ' δ ‖x.2‖ * radialTest φ x

lemma annulus_U {x : X} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hl : δ ≤ ‖x.2‖) (hu : ‖x.2‖ ≤ 2*δ) :
    ‖U T ξ x‖ ≤ Real.log (1+‖ξ‖^2) + 2*|Real.log δ| := by
  have hp := hδ.trans_le hl
  obtain ⟨h1,h2⟩ := log_estimates_norm T ξ x.1 hp (by linarith)
  rw [one_div, Real.log_inv,Real.log_pow] at h2
  norm_num at h2
  have h0 := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg ‖ξ‖) : 1 ≤ 1 + ‖ξ‖^2)
  rw [U,dite_eq_left hp,Real.norm_eq_abs,abs_le]
  constructor
  · linarith only [h1,abs_nonneg (Real.log δ)]
  · linarith only [h2,h0,Real.log_le_log hδ hl,neg_le_abs (Real.log δ)]

theorem annular_error_bound {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
      ‖∫ x : X, error T ξ φ δ x‖ ≤
        M * (Real.log (1 + ‖ξ‖^2) * δ + 2 * |Real.log δ * δ|) := by
  let K := Prod.fst '' tsupport (fderiv ℝ φ)
  have hK : IsCompact K := (hc.fderiv ℝ).isCompact.image continuous_fst
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hφ.continuous_fderiv (by norm_num))
  have hp : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨C,hC,hcu⟩ := transition_bound
  refine ⟨4 * volume.real K * Real.pi * B * C, by positivity, ?_⟩
  intro δ hδ hδ'
  let S := K ×ˢ closedBall (0:ℂ) (2*δ)
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have hout : ∀ x ∉ S, error T ξ φ δ x = 0 := by
    intro x hx
    by_cases hd : fderiv ℝ φ x = 0
    · simp [error,radialTest,hd]
    by_cases he : χ' δ ‖x.2‖ = 0
    · simp [error,he]
    have hmem : x ∈ tsupport (fderiv ℝ φ) :=
      not_not.mp (fun hn => hd (image_eq_zero_of_notMem_tsupport hn))
    exact (hx ⟨⟨x,hmem,rfl⟩, by
      rw [mem_closedBall,dist_zero_right]; exact (χ'_support hδ he).2⟩).elim
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  let M := Real.log (1 + ‖ξ‖^2) + 2 * |Real.log δ|
  have hm : 0 ≤ M := add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
    (by positivity)
  have he : ∀ x ∈ S, ‖error T ξ φ δ x‖ ≤ M * (C/δ) * B := by
    intro x _
    by_cases hz : χ' δ ‖x.2‖ = 0
    · rw [error,hz,mul_zero,zero_mul,norm_zero]
      positivity
    obtain ⟨hl,hu⟩ := χ'_support hδ hz
    have hd : ‖χ' δ ‖x.2‖‖ ≤ C/δ := by
      rw [χ',norm_div,Real.norm_of_nonneg hδ.le]
      exact div_le_div_of_nonneg_right (hcu _) hδ.le
    rw [error,norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (annulus_U T ξ hδ hδ' hl hu) hd (norm_nonneg _) hm)
      ((radialTest_bound _ _).trans (hB _)) (norm_nonneg _) (by positivity)
  refine (norm_setIntegral_le_of_norm_le_const hS.measure_lt_top he).trans_eq ?_
  unfold M S
  rw [tube_volume _ (by positivity),abs_mul,abs_of_pos hδ]
  field_simp
  ring

theorem annular_error_limit {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun δ => ∫ x : X, error T ξ φ δ x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := annular_error_bound T ξ hφ hc
  have hlog : Tendsto (fun δ => Real.log δ * δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : Tendsto (fun δ => M * (Real.log (1+‖ξ‖^2) * δ + 2 * |Real.log δ * δ|))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero,mul_zero,add_zero] using
      ((hid.const_mul (Real.log (1+‖ξ‖^2))).add (hlog.abs.const_mul 2)).const_mul M
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with δ hδ hδ'
  exact hM δ hδ (le_of_lt hδ')

open Determinant.Reflection

/-- Laplacian in the four ordinary coordinate directions. -/
def lap (φ : X → ℝ) (x : X) : ℝ :=
  let d := fderiv ℝ (fderiv ℝ φ) x
  d PDE.A PDE.A + d PDE.B PDE.B + d PDE.C PDE.C + d PDE.D PDE.D

theorem lap_continuous {φ : X → ℝ} (h : ContDiff ℝ 2 φ) : Continuous (lap φ) := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hq (e : X) : Continuous (fun x => fderiv ℝ (fderiv ℝ φ) x e e) :=
    (hd.clm_apply continuous_const).clm_apply continuous_const
  exact (((hq PDE.A).add (hq PDE.B)).add (hq PDE.C)).add (hq PDE.D)

theorem lap_compact {φ : X → ℝ} (hc : HasCompactSupport φ) :
    HasCompactSupport (lap φ) := by
  refine ((hc.fderiv ℝ).fderiv ℝ).mono ?_
  intro x hx
  change lap φ x ≠ 0 at hx
  change fderiv ℝ (fderiv ℝ φ) x ≠ 0
  intro h
  exact hx (by simp [lap,h])

/-- Only the integration-by-parts inequality away from the plane is
an input. The singularity is integrable, the cutoff integral converges,
and the annular cross term vanishes. -/
theorem distribution_of_ibp {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ)
    (hibp : ∀ δ : ℝ, 0 < δ →
      (∫ x : X, χ δ ‖x.2‖ * (U T ξ x * lap φ x)) ≤ -∫ x : X, error T ξ φ δ x) :
    (∫ x : X, U T ξ x * lap φ x) ≤ 0 := by
  have he := (annular_error_limit T ξ hφ hc).neg
  rw [neg_zero] at he
  refine le_of_tendsto_of_tendsto (cutoff_limit T ξ (lap_continuous hφ) (lap_compact hc))
    he ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hibp δ hδ

theorem error_integrable {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (error T ξ φ δ) := by
  have hφ' := hφ.continuous_fderiv (by norm_num)
  have hcs : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hc' : Continuous (fun x : X => χ' δ ‖x.2‖) :=
    (hcs.comp ((continuous_snd.norm.div_const δ).sub continuous_const)).div_const _
  have hm : Measurable (radialTest φ) := by
    have hv : Measurable radialUnit := measurable_const.prodMk
      (measurable_snd.norm.inv.smul measurable_snd)
    exact (show Continuous (fun p : ((ℂ × ℂ) →L[ℝ] ℝ) × (ℂ × ℂ) => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).measurable.comp (hφ'.measurable.prodMk hv)
  obtain ⟨C,hC,hcu⟩ := transition_bound
  have hi : Integrable (fun x => U T ξ x * ‖fderiv ℝ φ x‖) :=
    (U_locally_integrable T ξ).integrable_smul_right_of_hasCompactSupport hφ'.norm
      (hc.fderiv ℝ).norm
  refine (hi.norm.mul_const (C/δ)).mono' (((measurable_U T ξ).mul hc'.measurable).mul hm
    |>.aestronglyMeasurable) ?_
  filter_upwards with x
  have hd : ‖χ' δ ‖x.2‖‖ ≤ C/δ := by
    rw [χ',norm_div,Real.norm_of_nonneg hδ.le]
    exact div_le_div_of_nonneg_right (hcu _) hδ.le
  rw [error,norm_mul,norm_mul,norm_mul,norm_norm,mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (radialTest_bound _ _) (norm_nonneg _))
    hd (norm_nonneg _) (by positivity)

theorem cut_integrable {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (δ : ℝ) :
    Integrable (fun x : X => χ δ ‖x.2‖ * (U T ξ x * lap φ x)) := by
  have hi : Integrable (fun x => U T ξ x * lap φ x) :=
    (U_locally_integrable T ξ).integrable_smul_right_of_hasCompactSupport
      (lap_continuous hφ) (lap_compact hc)
  have h : Continuous (fun x : X => χ δ ‖x.2‖) :=
    Real.smoothTransition.continuous.comp
      ((continuous_snd.norm.div_const δ).sub continuous_const)
  refine hi.bdd_mul (c := 1) h.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [χ,Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

end Hyponormal.AcrossPlane
