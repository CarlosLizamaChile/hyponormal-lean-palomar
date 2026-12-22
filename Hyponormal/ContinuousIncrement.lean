module

public import Hyponormal.Potential

@[expose] public section


/-!
# Section 5. The full radial limit from ball averages

This variant does not require the harmonic mean-value formula for *any* kernel.
Instead, on the plane a small relative aperture costs an error estimated by
a constant times κ times a radial majorant. The error tends to zero with κ
at every center of finite quadratic density. Off the plane we compare the two
averages at distant poles directly. Both arguments apply to all radii.
-/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal MeasureTheory

namespace Hyponormal.Potential

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  {ν μ μ₀ μ₁ σ : Measure X} {V : ℝ}

section Kernels
variable (hV : 0 < V)
  (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
    ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)

include hV hvol in
/-- For a pole away from the ball we compare with the value at its center.
This is a quantitative replacement for the mean value formula. -/
theorem ballKernel_error {b x : X} {R : ℝ} (hR : 0 < R) (hsep : 2*R ≤ dist x b) :
    |ballKernel ν b R x - 1 / dist x b ^ 2| ≤ 32 * R / dist x b ^ 3 := by
  have hp : 0 < dist x b := by linarith
  have hv : 0 < ν.real (closedBall b R) := by rw [(hvol b R hR).2]; positivity
  have : IsFiniteMeasure (ν.restrict (closedBall b R)) :=
    isFiniteMeasure_restrict.mpr (hvol b R hR).1.ne
  let f := fun y => 1 / (dist y x)^2
  let c := 1 / dist x b ^ 2
  let d := 32 * R / dist x b ^ 3
  have hb : ∀ᵐ y ∂ν.restrict (closedBall b R), |f y - c| ≤ d := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [mem_closedBall] at hy
    unfold f c d
    refine inverse_square_change hR hp ?_ (by linarith) ?_
    · linarith [dist_triangle x y b, dist_comm x y]
    · rw [dist_comm x b]
      exact (abs_dist_sub_le y b x).trans (by linarith)
  have hi : Integrable (fun y => f y - c) (ν.restrict (closedBall b R)) := by
    have hm : Measurable f :=
      measurable_const.div (((continuous_id.dist continuous_const).pow 2).measurable)
    apply (integrable_const d).mono' (hm.sub measurable_const).aestronglyMeasurable
    change ∀ᵐ y ∂ν.restrict (closedBall b R), ‖f y - c‖ ≤ d
    simpa only [Real.norm_eq_abs] using hb
  have hf : Integrable f (ν.restrict (closedBall b R)) := by
    have h := hi.add (integrable_const c)
    change Integrable (fun y => f y - c + c) _ at h
    simpa only [sub_add_cancel] using h
  have hle := abs_integral_le_integral_abs.trans
    (integral_mono_ae hi.abs (integrable_const d) hb)
  rw [integral_sub hf (integrable_const _), setIntegral_const, setIntegral_const,
      smul_eq_mul, smul_eq_mul] at hle
  change |(∫ y in closedBall b R, f y ∂ν) / ν.real (closedBall b R) - c| ≤ d
  rw [div_sub' hv.ne', abs_div, abs_of_pos hv, div_le_iff₀ hv, mul_comm d]
  exact hle

variable [SecondCountableTopology X]

include hvol in
theorem ballKernel_measurable (b : X) {R : ℝ} (hR : 0 < R) :
    Measurable (ballKernel ν b R) := by
  have : IsFiniteMeasure (ν.restrict (closedBall b R)) :=
    isFiniteMeasure_restrict.mpr (hvol b R hR).1.ne
  have hm : Measurable (fun p : X × X => 1 / dist p.2 p.1 ^ 2) :=
    measurable_const.div (((continuous_snd.dist continuous_fst).pow 2).measurable)
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := ν.restrict (closedBall b R))).measurable.div measurable_const

include hV hvol in
theorem ballKernel_integrable [IsFiniteMeasure μ] (b : X) {R : ℝ} (hR : 0 < R) :
    Integrable (ballKernel ν b R) μ := by
  apply (integrable_const (2 / R^2)).mono' (ballKernel_measurable hvol b hR).aestronglyMeasurable
  filter_upwards with x
  have hb := ballKernel_bound hV hR hvol b x
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

end Kernels

section Compare
variable (hV : 0 < V)
  (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
    ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)

include hV hvol in
theorem far_ball_bound {a b w x : X} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ < 1/2)
    (hfar : 2*r < dist x a) (hb : dist b a ≤ r) (hw : dist w a ≤ r/2) :
    |ballKernel ν b (κ*r) x - ballKernel ν w (κ*(r/2)) x| ≤
      544*r / dist x a ^ 3 := by
  have hp : 0 < dist x a := by linarith
  have helper (v : X) (t : ℝ) (ht : 0 < t) (ht' : t ≤ r) (hv : dist v a ≤ t) :
      |ballKernel ν v (κ*t) x - 1 / dist x v ^ 2| ≤ 256*r / dist x a ^ 3 := by
    have hv' : dist x a / 2 ≤ dist x v := by linarith [dist_triangle x v a]
    have hkr : 2 * (κ*t) < t := by nlinarith
    refine (ballKernel_error hV hvol (mul_pos hκ ht) (by linarith : 2*(κ*t) ≤ dist x v)).trans ?_
    calc
      _ ≤ 32 * r / (dist x a / 2)^3 :=
        div_le_div₀ (by positivity) (by linarith) (by positivity)
          (pow_le_pow_left₀ (by positivity) hv' _)
      _ = _ := by ring
  have h1 := helper b r hr le_rfl hb
  have h2 := helper w _ (half_pos hr) (half_le_self hr.le) hw
  have h3 := far_kernel_bound hr hfar hb hw
  simp only [abs_le, mul_div_assoc] at h1 h2 h3 ⊢
  constructor <;> linarith

include hV hvol in
theorem axis_ball_bound {a b x : X} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ < 1/2)
    (hpyt : dist x b ^ 2 = dist x a ^ 2 + r^2) :
    |ballKernel ν b (κ*r) x - (dist x a ^ 2 + r^2)⁻¹| ≤
      (32 * κ) * majorant (fun y => dist y a) r x := by
  have hmax : max r (dist x a) ≤ dist x b := by
    apply max_le
    · exact (sq_le_sq₀ hr.le dist_nonneg).mp (by linarith [sq_nonneg (dist x a)])
    · exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith [sq_nonneg r])
  have hp : 0 < max r (dist x a) := hr.trans_le (le_max_left _ _)
  have hle : 2 * (κ*r) ≤ dist x b := by
    apply le_trans _ ((le_max_left _ _).trans hmax)
    nlinarith
  rw [← hpyt, ← one_div]
  refine (ballKernel_error hV hvol (mul_pos hκ hr) hle).trans ?_
  unfold majorant
  rw [← mul_div_assoc, mul_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hp.le hmax _)
end Compare


section Integral

variable [SecondCountableTopology X] [IsFiniteMeasure μ]
  (hV : 0 < V)
  (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
    ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)

include hV hvol in
theorem axis_average_error {a b : X} {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hκ' : κ < 1/2)
    (hpyt : ∀ᵐ x ∂μ, dist x b ^ 2 = dist x a ^ 2 + r^2) :
    |(∫ x, ballKernel ν b (κ*r) x ∂μ) - axial μ (fun x => dist x a ^ 2) (r^2)| ≤
      (32 * κ) * ∫ x, majorant (fun y => dist y a) r x ∂μ := by
  have hm : Measurable (fun x => dist x a) := (continuous_id.dist continuous_const).measurable
  have hf : Integrable (fun x => (dist x a ^ 2 + r^2)⁻¹) μ := by
    apply (integrable_const ((r^2)⁻¹)).mono'
      ((hm.pow_const 2).add measurable_const).inv.aestronglyMeasurable
    filter_upwards with x
    change ‖(dist x a ^ 2 + r^2)⁻¹‖ ≤ (r^2)⁻¹
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (dist x a ^ 2 + r^2)⁻¹)]
    simpa only [one_div] using one_div_le_one_div_of_le (sq_pos_of_pos hr)
      (le_add_of_nonneg_left (sq_nonneg (dist x a)))
  have hg := ballKernel_integrable (μ := μ) hV hvol b (mul_pos hκ hr)
  unfold axial
  rw [← integral_sub hg hf, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (hg.sub hf).abs ((majorant_integrable hm hr).const_mul _) ?_)
  filter_upwards [hpyt] with x hx
  exact axis_ball_bound hV hvol hr hκ hκ' hx

include hV hvol in
theorem off_average_increment {a : X} {z : ℝ → X} {κ : ℝ} (hκ : 0 < κ)
    (hκ' : κ < 1/2) (hz : ∀ r : ℝ, 0 < r → dist (z r) a ≤ r)
    (hdens : Tendsto (fun t : ℝ => μ.real (closedBall a t) / t^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ =>
      (∫ x, ballKernel ν (z (r/2)) (κ*(r/2)) x ∂μ) -
      (∫ x, ballKernel ν (z r) (κ*r) x ∂μ)) (𝓝[>] 0) (𝓝 0) := by
  let f := fun r x => ballKernel ν (z r) (κ*r) x
  have hm (r : ℝ) (hr : 0 < r) : Measurable (f r) :=
    ballKernel_measurable hvol _ (mul_pos hκ hr)
  have hi (r : ℝ) (hr : 0 < r) : Integrable (f r) μ :=
    ballKernel_integrable hV hvol _ (mul_pos hκ hr)
  let C := max (10/κ^2) 544
  have H := (off_plane_L1 (ρ := fun x => dist x a)
    (continuous_id.dist continuous_const).measurable hdens
    (f := fun r x => f r x - f (r/2) x)
    (fun r hr => (hm r hr).sub (hm _ (half_pos hr))) (show 0 ≤ C from le_max_of_le_right (by norm_num))
    (fun r hr x _ => (near_kernel_bound hV hr hκ hvol _ _ _).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
    (fun r hr x hx => (far_ball_bound hV hvol hr hκ hκ' hx (hz r hr) (hz _ (half_pos hr))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
        (by positivity)))).2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ H
  filter_upwards [self_mem_nhdsWithin] with r hr
  change ‖(∫ x, f (r/2) x ∂μ) - ∫ x, f r x ∂μ‖ ≤ _
  rw [norm_sub_rev, ← integral_sub (hi r hr) (hi _ (half_pos hr)), Real.norm_eq_abs]
  exact abs_integral_le_integral_abs

omit [SecondCountableTopology X] in
theorem majorant_eventually_bounded {a : X} {θ : ℝ} (hθ : 0 ≤ θ)
    (hdens : Tendsto (massRatio μ (fun x => dist x a ^ 2)) (𝓝[>] 0) (𝓝 θ)) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∫ x, majorant (fun y => dist y a) r x ∂μ) ≤ C := by
  have ht : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (0:ℝ)) (tendsto_id.pow 2) :
       Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 ((0:ℝ)^2)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sq_pos_of_pos (show 0 < t from ht)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hdens.comp ht) 1 zero_lt_one
  let u := δ/2
  have hu : 0 < u := half_pos hδ
  have hm : ∀ t : ℝ, 0 < t → t < 2*u → μ.real {x | dist x a ≤ t} / t^2 < θ+1 := by
    intro t ht htu
    have htd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      unfold u at htu
      linarith
    have h := hδ' ht htd
    have he : {x | dist x a ^ 2 ≤ t^2} = {x | dist x a ≤ t} := by
      ext x
      exact sq_le_sq₀ dist_nonneg ht.le
    simp only [Real.dist_eq, Function.comp_apply, massRatio, he, abs_lt] at h
    linarith only [h.2]
  refine ⟨8*(θ+1) + μ.real univ / u^3, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with r hr hr'
  exact (majorant_linear_bound (ρ := fun y => dist y a)
    (continuous_id.dist continuous_const).measurable
    (by positivity) hu hm hr).trans
    (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (le_of_lt hr')))

end Integral


section Limit

/- Density of the finite restriction to the axis belongs to L¹. -/
omit [MetricSpace X] [BorelSpace X] in
theorem density_integrable (μ σ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun a => (μ.rnDeriv σ a).toReal) σ :=
  integrable_toReal_of_lintegral_ne_top (μ.measurable_rnDeriv σ).aemeasurable
    (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top μ univ)).ne

private lemma square_down : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.pow 2) :
      Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 ((0:ℝ)^2)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sq_pos_of_pos (show 0 < t from ht)

private lemma half_down : Tendsto (fun r : ℝ => r/2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.div_const 2) :
      Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝 ((0:ℝ)/2)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact half_pos (show 0 < t from ht)

private lemma aperture {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/2 ∧ -4 * Real.log (1-κ) + 32 * κ * C < ε := by
  have ht : ContinuousAt (fun κ : ℝ => -4 * Real.log (1-κ) + 32 * κ * C) 0 := by
    have hh : ContinuousAt (fun κ : ℝ => Real.log (1 - κ)) 0 :=
      (Real.continuousAt_log (by norm_num : (1:ℝ) - 0 ≠ 0)).comp
        (continuousAt_const.sub continuousAt_id)
    exact (continuousAt_const.mul hh).add
      ((continuousAt_const.mul continuousAt_id).mul continuousAt_const)
  have ha : ∀ᶠ κ in 𝓝[>] (0:ℝ), -4 * Real.log (1-κ) + 32 * κ * C < ε :=
    (tendsto_nhdsWithin_of_tendsto_nhds ht.tendsto).eventually
      (gt_mem_nhds (by simpa using hε))
  have h : ∀ᶠ κ in 𝓝[>] (0:ℝ), 0 < κ ∧ κ < 1/2 ∧
      -4 * Real.log (1-κ) + 32 * κ * C < ε := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)), ha] with κ hκ hκ' he
    exact ⟨hκ,hκ',he⟩
  exact h.exists

variable [SecondCountableTopology X] [HasBesicovitchCovering X]
    [IsLocallyFiniteMeasure σ] [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {Ω : Set X} {z : X → ℝ → X} {h u : X → ℝ → ℝ}

/-- The continuous radial increment in Lemma 5.1. The only information
about the averaging operation is the comparison with U and the volume
of balls. In particular we do not assume the mean value property. -/
theorem increments_from_ball_averages (hV : 0 < V)
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)
    (hΩ : MeasurableSet Ω) (hsing : μ₁ ⟂ₘ σ)
    (harea : ∀ᵐ a ∂σ, ∀ t : ℝ, 0 < t → σ.real (closedBall a t) = t^2)
    (hz : ∀ a ∈ Ω, ∀ r : ℝ, 0 < r → dist (z a r) a ≤ r)
    (hpyt : ∀ a ∈ Ω, ∀ r : ℝ, 0 < r →
      ∀ᵐ x ∂μ₀, dist x (z a r) ^ 2 = dist x a ^ 2 + r^2)
    (hh : ∀ a ∈ Ω, ContinuousAt (h a) 0)
    (havg : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∀ η : ℝ, 0 < η →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ Ω,
        |u a r - (h a r + ∫ x, ballKernel ν (z a r) (κ*r) x ∂(μ₀ + μ₁))| ≤
          -4 * Real.log (1-κ) + η) :
    ∀ᵐ a ∂σ.restrict Ω, Tendsto (fun r => u a (r/2) - u a r) (𝓝[>] 0)
      (𝓝 ((μ₀.rnDeriv σ a).toReal * Real.log 4)) := by
  filter_upwards [ae_restrict_mem (μ := σ) hΩ,
    ae_restrict_of_ae (axial_density μ₀ harea),
    ae_restrict_of_ae (singular_quadratic_density hsing harea)] with a ha hax hoff
  obtain ⟨C,hC⟩ := majorant_eventually_bounded ENNReal.toReal_nonneg hax
  have hax' := (axial_increment (q := fun x => dist x a ^ 2) ((continuous_id.dist continuous_const).pow 2).measurable
    (fun x => sq_nonneg _) hax).comp square_down
  have hl := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (hh a ha).tendsto
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨κ,hκ,hκ',hsmall⟩ := aperture (by positivity : 0 < ε/8) C
  have ho := off_average_increment hV hvol hκ hκ' (hz a ha) hoff
  let P := fun r : ℝ => axial μ₀ (fun x => dist x a ^ 2) (r^2)
  let Q := fun r : ℝ => ∫ x, ballKernel ν (z a r) (κ*r) x ∂μ₁
  have happrox : ∀ᶠ r in 𝓝[>] (0:ℝ), |u a r - (h a r + P r + Q r)| ≤ ε/4 := by
    filter_upwards [self_mem_nhdsWithin, hC, havg κ hκ hκ' (ε/8) (by positivity)]
      with r hr hrC hrh
    change 0 < r at hr
    have hbound := hrh a ha
    rw [integral_add_measure (ballKernel_integrable hV hvol _ (mul_pos hκ hr))
      (ballKernel_integrable hV hvol _ (mul_pos hκ hr))] at hbound
    have herr := (axis_average_error hV hvol hr hκ hκ' (hpyt a ha r hr)).trans
      (mul_le_mul_of_nonneg_left hrC (by positivity))
    unfold P Q
    rw [abs_le] at hbound herr ⊢
    constructor <;> linarith only [hbound.1,hbound.2,herr.1,herr.2,hsmall]
  have hpp : Tendsto (fun r : ℝ => P (r/2) - P r) (𝓝[>] 0)
      (𝓝 ((μ₀.rnDeriv σ a).toReal * Real.log 4)) := by
    refine hax'.congr' (Eventually.of_forall fun r => ?_)
    simp only [P, Function.comp_apply, show r^2/4 = (r/2)^2 by ring]
  have hq : Tendsto (fun r : ℝ => Q (r/2) - Q r) (𝓝[>] 0) (𝓝 0) := ho
  have hlim := ((((hl.comp half_down).sub hl).add hpp).add hq)
  rw [sub_self, zero_add, add_zero] at hlim
  filter_upwards [happrox, half_down.eventually happrox,
    Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)] with r h0 h1 he
  simp only [Function.comp_apply, Real.dist_eq, abs_lt] at he
  rw [Real.dist_eq, abs_lt]
  rw [abs_le] at h0 h1
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,he.1,he.2]

end Limit


section Lower

variable [SecondCountableTopology X] [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]
    {Ω : Set X} {z : X → ℝ → X} {h u : X → ℝ → ℝ}

/-- A lower bound for a ball average on an interior subdisk. We use
density domination before changing the averaging kernel. This keeps the
error term uniform on the subdisk, even at singular points of μ₀. -/
theorem disk_average_lower (hV : 0 < V)
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)
    {a b : X} {c L r : ℝ} (hc : 0 < c) (hL : 0 < L) (hr : 0 < r) (hr' : r ≤ 1)
    (harea : ∀ t : ℝ, 0 ≤ t → σ (closedBall a t) = ENNReal.ofReal (t^2))
    (hle : ENNReal.ofReal c • σ.restrict (closedBall a L) ≤ μ₀)
    (hpyt : ∀ᵐ x ∂μ₀, dist x b ^ 2 = dist x a ^ 2 + r^2) :
    c * (Real.log (L^2) - Real.log (r^2)) - 8 * (8*(c+1) + c*L^2) ≤
      ∫ x, ballKernel ν b ((1/4)*r) x ∂(μ₀ + μ₁) := by
  let B := closedBall a L
  let m := ENNReal.ofReal c • σ.restrict B
  have : IsFiniteMeasure m := isFiniteMeasure_of_le μ₀ hle
  have hm : m ≤ μ₀ + μ₁ := Measure.le_add_right hle
  have hpos (x : X) : 0 ≤ ballKernel ν b ((1/4)*r) x :=
    (ballKernel_bound hV (by positivity) hvol _ _).1
  refine le_trans ?_ (integral_mono_measure hm (Eventually.of_forall hpos)
    (ballKernel_integrable hV hvol b (by positivity)))
  have hmreal (A : Set X) : m.real A = c * (σ.restrict B).real A := by
    unfold m
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc.le]
    rfl
  have hm' : m.real univ = c * L^2 := by
    rw [hmreal, measureReal_restrict_apply_univ, measureReal_def,
      harea L hL.le, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hmass (t : ℝ) (ht : 0 < t) (_ : t < 2*1) :
      m.real {x | dist x a ≤ t} / t^2 < c+1 := by
    change m.real (closedBall a t) / t^2 < c+1
    have hfin : σ (closedBall a t) ≠ ∞ := by rw [harea t ht.le]; finiteness
    rw [hmreal, measureReal_restrict_apply measurableSet_closedBall]
    have hle' : σ.real (closedBall a t ∩ B) ≤ t^2 := by
      have hle' := measureReal_mono (inter_subset_left (s := closedBall a t) (t := B)) hfin
      rw [measureReal_def σ (closedBall a t), harea t ht.le,
        ENNReal.toReal_ofReal (sq_nonneg _)] at hle'
      exact hle'
    rw [div_lt_iff₀ (sq_pos_of_pos ht)]
    exact (mul_le_mul_of_nonneg_left hle' hc.le).trans_lt (by nlinarith [sq_pos_of_pos ht])
  have hmaj := majorant_linear_bound (ρ := fun y => dist y a)
    (continuous_id.dist continuous_const).measurable
    (show 0 < c+1 by positivity) zero_lt_one hmass hr
  rw [hm', one_pow, div_one] at hmaj
  have hbound := hmaj.trans (add_le_add le_rfl
    (mul_le_of_le_one_right (by positivity : 0 ≤ c * L^2) hr'))
  have herr := axis_average_error hV hvol hr (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (show ∀ᵐ x ∂m, dist x b ^ 2 = dist x a ^ 2 + r^2 from
      hpyt.filter_mono (ae_mono hle))
  have hll : c * (Real.log (L^2) - Real.log (r^2)) ≤
      axial m (fun x => dist x a ^ 2) (r^2) := by
    unfold axial m B
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
      disk_potential hL (sq_pos_of_pos hr) harea,
      Real.log_div (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.log_le_log (by positivity)
      (le_add_of_nonneg_right (sq_nonneg _))) _) hc.le
  linarith only [hll, hbound, (abs_le.mp herr).1]

/-- The uniform lower bound of Lemma 5.1 for all sufficiently small radii,
with coefficient c. The error estimate is needed for one fixed aperture. -/
theorem lower_from_ball_averages (hV : 0 < V)
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)
    (hΩ : MeasurableSet Ω)
    (hpyt : ∀ a ∈ Ω, ∀ r : ℝ, 0 < r →
      ∀ᵐ x ∂μ₀, dist x (z a r) ^ 2 = dist x a ^ 2 + r^2)
    (havg : ∀ κ : ℝ, 0 < κ → κ < 1/2 → ∀ η : ℝ, 0 < η →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ Ω,
        |u a r - (h a r + ∫ x, ballKernel ν (z a r) (κ*r) x ∂(μ₀ + μ₁))| ≤
          -4 * Real.log (1-κ) + η)
    {D : Set X} {L c A : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hsub : ∀ a ∈ D, closedBall a L ⊆ Ω)
    (hareaD : ∀ a ∈ D, ∀ t : ℝ, 0 ≤ t → σ (closedBall a t) = ENNReal.ofReal (t^2))
    (hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ D, A ≤ h a r)
    (hθ : ∀ᵐ a ∂σ.restrict Ω, c ≤ (μ₀.rnDeriv σ a).toReal) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ D, c * (-Real.log (r^2)) - C ≤ u a r := by
  refine ⟨-4 * Real.log (1-1/4) + 1 + 8 * (8*(c+1) + c*L^2) - A - c*Real.log (L^2), ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    havg (1/4) (by norm_num) (by norm_num) 1 zero_lt_one, hh] with r hr hr' hav hh'
  intro a ha
  have ha' : a ∈ Ω := hsub a ha (mem_closedBall_self hL.le)
  have hdom : ENNReal.ofReal c • σ.restrict (closedBall a L) ≤ μ₀ := by
    apply density_dominates (σ := σ) (hsub a ha)
    filter_upwards [ae_restrict_mem (μ := σ) hΩ, hθ] with x _ hx
    exact hx
  have hlo := disk_average_lower (μ₁ := μ₁) hV hvol hc hL hr
    (show r ≤ 1 from le_of_lt hr') (hareaD a ha) hdom (hpyt a ha' r hr)
  linarith only [hlo, hh' a ha, (abs_le.mp (hav a ha')).1]

end Lower

end Hyponormal.Potential
