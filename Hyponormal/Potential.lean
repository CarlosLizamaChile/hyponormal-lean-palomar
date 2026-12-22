module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Section 5. Dyadic increments and the common compact set

The index n represents radius 2⁻ⁿ. The hypotheses supplied by earlier parts of the
argument are explicit. In particular the divergence hypothesis is a statement
about an actual Lebesgue integral, not a preselected set of small increments.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Hyponormal.Potential

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Uniform linear growth of the potential on a finite measure subdisk forces
summability of the norms in Proposition 3.3. -/
theorem summable_of_potential_lower_bound {D : Set X} (hD : μ D < ∞)
    {b d : ℕ → X → ℝ} (hb : ∀ n a, 0 < b n a)
    (hd : ∀ n a, (d n a)^2 ≤ b n a)
    {c C : ℝ} (hc : 0 < c)
    (hlower : ∀ᶠ n : ℕ in atTop, ∀ a ∈ D,
      c * n * Real.log 4 - C ≤ -Real.log (b n a)) :
    Summable (fun n => Real.sqrt (∫ a in D, (d n a)^2 ∂μ)) := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hneg : -(c * Real.log 4) / 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hc h4)) (by norm_num)
  have hgeom := (Real.summable_exp_nat_mul_iff.mpr hneg).mul_left
    (Real.sqrt (Real.exp C * μ.real D))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlower
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (fun n => Real.sqrt_nonneg _) ?_
    ((summable_nat_add_iff N).mpr hgeom)
  intro n
  have bound (a : X) (ha : a ∈ D) :
      ‖(d (n + N) a)^2‖ ≤ Real.exp (C - c * (↑(n + N) : ℝ) * Real.log 4) := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine (hd _ _).trans ?_
    rw [← Real.log_le_iff_le_exp (hb _ _)]
    linarith only [hN (n + N) (Nat.le_add_left _ _) a ha]
  have hint := norm_setIntegral_le_of_norm_le_const hD bound
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le, ?_⟩
  refine (le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hint)).trans ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (Real.exp_pos _).le measureReal_nonneg),
      sq (Real.exp _), ← Real.exp_add, mul_right_comm (Real.exp C), ← Real.exp_add]
  exact le_of_eq (by ring_nf)

omit [MeasurableSpace X] in
/-- Off the spectrum, 4ⁿ bₙ = jₙ has a finite positive limit. The potential
increment therefore tends to log 4. -/
theorem outside_increment {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {j : ℝ} (hj : 0 < j)
    (hlim : Tendsto (fun n : ℕ => (4:ℝ)^n * b n) atTop (𝓝 j)) :
    Tendsto (fun n => Real.log (b n) - Real.log (b (n+1))) atTop (𝓝 (Real.log 4)) := by
  have h := hlim.log hj.ne'
  have ht := (h.sub (h.comp (tendsto_add_atTop_nat 1))).add_const (Real.log 4)
  rw [sub_self, zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, Real.log_mul (pow_ne_zero _ (by norm_num : (4:ℝ) ≠ 0))
    (hb _).ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
  ring

/-- Corollary 5.2. We use an outer disk Ω and a relatively compact subdisk D
meeting the spectrum S. The two outputs of Lemma 5.1 are hinc and hpot.
The proof takes closed intersections in S, so no regularity assumption on μ
is needed. -/
theorem common_compact_tail [TopologicalSpace X]
    {S Ω D : Set X} (hS : IsCompact S) (hD : μ D < ∞)
    {b d k : ℕ → X → ℝ} {θ : X → ℝ}
    (hb : ∀ n a, 0 < b n a) (hcont : ∀ n, Continuous (b n))
    (hd : ∀ n a, (d n a)^2 ≤ b n a)
    (hdiv : ¬ Summable (fun n => Real.sqrt (∫ a in D, (d n a)^2 ∂μ)))
    (hpot : ∀ c : ℝ, 0 < c → (∀ᵐ a ∂μ.restrict Ω, c ≤ θ a) →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ a ∈ D,
        c * n * Real.log 4 - C ≤ -Real.log (b n a))
    (hinc : ∀ᵐ a ∂μ.restrict Ω, Tendsto (fun n => Real.log (b n a) - Real.log (b (n+1) a))
      atTop (𝓝 (θ a * Real.log 4)))
    (hout : ∀ a ∉ S, ∃ j : ℝ, 0 < j ∧
      Tendsto (fun n : ℕ => (4:ℝ)^n * b n a) atTop (𝓝 j))
    (hreflect : ∀ n a, 0 ≤ k (n+1) a - k n a ∧
      k (n+1) a - k n a ≤ Real.log (b n a / b (n+1) a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Set X) (N : ℕ), IsCompact E ∧ E ⊆ S ∧ 0 < μ E ∧
      ∀ a ∈ E, ∀ n ≥ N, Real.exp (-ε) * b n a ≤ b (n+1) a ∧
        0 ≤ k (n+1) a - k n a ∧ k (n+1) a - k n a ≤ ε := by
  let Δ (n : ℕ) (a : X) := Real.log (b n a) - Real.log (b (n+1) a)
  let tail (N : ℕ) := S ∩ ⋂ n ≥ N, {a | Δ n a ≤ ε}
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpos : ∃ N, 0 < μ (tail N) := by
    by_contra! hall
    have hnull : ∀ᵐ a ∂μ, ∀ N, a ∉ tail N := by
      refine ae_all_iff.mpr fun N => ae_iff.mpr ?_
      simpa using (nonpos_iff_eq_zero.mp (hall N))
    let c := min (ε / Real.log 4) 1
    have hc : 0 < c := lt_min (div_pos hε h4) zero_lt_one
    have hθ : ∀ᵐ a ∂μ.restrict Ω, c ≤ θ a := by
      filter_upwards [hinc, ae_restrict_of_ae hnull] with a ha hnone
      by_contra! hsmall
      have hl : θ a * Real.log 4 < ε :=
        (lt_div_iff₀ h4).mp (lt_of_lt_of_le hsmall (min_le_left _ _))
      have haS : a ∈ S := by
        by_contra hnot
        obtain ⟨j, hj, hjlim⟩ := hout a hnot
        have hsame := tendsto_nhds_unique ha
          (outside_increment (b := fun n => b n a) (fun n => hb n a) hj hjlim)
        have hlt : θ a < 1 := lt_of_lt_of_le hsmall (min_le_right _ _)
        exact (mul_lt_of_lt_one_left h4 hlt).ne hsame
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds hl))
      exact hnone N ⟨haS, mem_iInter₂.mpr (fun n hn => (hN n hn).le)⟩
    obtain ⟨C, hC⟩ := hpot c hc hθ
    exact hdiv (summable_of_potential_lower_bound hD hb hd hc hC)
  obtain ⟨N, hN⟩ := hpos
  have hclosed (n : ℕ) : IsClosed {a | Δ n a ≤ ε} :=
    isClosed_le (((hcont n).log (fun a => (hb n a).ne')).sub
      ((hcont (n+1)).log (fun a => (hb (n+1) a).ne'))) continuous_const
  refine ⟨tail N, N, hS.inter_right (isClosed_iInter fun n =>
    isClosed_iInter fun _ => hclosed n), inter_subset_left, hN, ?_⟩
  intro a ha n hn
  have hΔ : Real.log (b n a) - Real.log (b (n+1) a) ≤ ε :=
    mem_iInter₂.mp ha.2 n hn
  refine ⟨?_, (hreflect n a).1, (hreflect n a).2.trans ?_⟩
  · rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (hb n a)) (hb (n+1) a),
        Real.log_mul (Real.exp_pos _).ne' (hb n a).ne', Real.log_exp]
    linarith
  · rwa [Real.log_div (hb n a).ne' (hb (n+1) a).ne']

/-! ## Contribution of the measure off the plane in Lemma 5.1

Rather than indexing disjoint annuli, we use an equivalent dyadic recursion
for a single positive dominating kernel. Its integral I(r) satisfies
I(r) ≤ μ({ρ ≤ 2r})/r² + I(2r)/2. This accounts also for the far tail. -/

section OffPlane

variable [IsFiniteMeasure μ] {ρ : X → ℝ}

/-- Radial majorant for the difference of the two averaged potentials. -/
def majorant (ρ : X → ℝ) (r : ℝ) (x : X) : ℝ := r / (max r (ρ x))^3

omit [MeasurableSpace X] in
lemma majorant_nonneg {r : ℝ} (hr : 0 < r) (x : X) : 0 ≤ majorant ρ r x :=
  div_nonneg hr.le (pow_nonneg (hr.le.trans (le_max_left _ _)) _)

omit [MeasurableSpace X] in
lemma majorant_bound {r : ℝ} (hr : 0 < r) (x : X) :
    majorant ρ r x ≤ 1 / r^2 := by
  calc
    _ ≤ r / r^3 := div_le_div_of_nonneg_left hr.le (by positivity)
                     (pow_le_pow_left₀ hr.le (le_max_left _ _) _)
    _ = 1 / r^2 := by field_simp

lemma majorant_integrable (hρ : Measurable ρ) {r : ℝ} (hr : 0 < r) :
    Integrable (majorant ρ r) μ := by
  apply (integrable_const (1 / r^2)).mono'
  · exact (measurable_const.div ((measurable_const.max hρ).pow_const 3)).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_of_nonneg (majorant_nonneg hr x)]
    exact majorant_bound hr x

lemma majorant_step (hρ : Measurable ρ) {r : ℝ} (hr : 0 < r) :
    (∫ x, majorant ρ r x ∂μ) ≤ μ.real {x | ρ x ≤ 2*r} / r^2 +
      (1/2) * (∫ x, majorant ρ (2*r) x ∂μ) := by
  let S := {x | ρ x ≤ 2*r}
  have hs : MeasurableSet S := measurableSet_le hρ measurable_const
  have hr' : 0 < 2*r := by positivity
  have hi := ((integrable_const (μ := μ) (1 / r^2)).indicator hs)
  have hj := (majorant_integrable (μ := μ) hρ hr').const_mul (1/2)
  calc
    _ ≤ ∫ x, S.indicator (fun _ => 1 / r^2) x +
              (1/2) * majorant ρ (2*r) x ∂μ := by
      apply integral_mono (majorant_integrable hρ hr) (hi.add hj)
      intro x
      change majorant ρ r x ≤ S.indicator (fun _ => 1 / r^2) x +
        (1/2) * majorant ρ (2*r) x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact (majorant_bound hr x).trans (le_add_of_nonneg_right
          (mul_nonneg (by norm_num) (majorant_nonneg hr' x)))
      · rw [indicator_of_notMem hx, zero_add]
        have hx' : 2*r < ρ x := lt_of_not_ge hx
        unfold majorant
        rw [max_eq_right (by linarith : r ≤ ρ x), max_eq_right hx'.le]
        exact le_of_eq (by ring)
    _ = _ := by
      rw [integral_add hi hj, integral_indicator_const _ hs, smul_eq_mul,
          integral_const_mul]
      ring

/-- A uniform estimate with a linear error term outside the scale of the
density bound. The proof iterates the entire kernel inequality, so no
limit/sum interchange for shells is necessary. -/
theorem majorant_linear_bound (hρ : Measurable ρ) {η u : ℝ} (hη : 0 < η) (hu : 0 < u)
    (hm : ∀ t : ℝ, 0 < t → t < 2*u → μ.real {x | ρ x ≤ t} / t^2 < η)
    {r : ℝ} (hr : 0 < r) :
    (∫ x, majorant ρ r x ∂μ) ≤ 8*η + (μ.real univ / u^3) * r := by
  have hlarge (s : ℝ) (hs : u ≤ s) :
      (∫ x, majorant ρ s x ∂μ) ≤ 8*η + (μ.real univ / u^3) * s := by
    have hs' := hu.trans_le hs
    calc
      _ ≤ ∫ _ : X, (1 / s^2) ∂μ :=
        integral_mono (majorant_integrable hρ hs') (integrable_const _) (majorant_bound hs')
      _ = μ.real univ * (s / s^3) := by
        rw [integral_const, smul_eq_mul]
        field_simp
      _ ≤ μ.real univ * (s / u^3) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hs'.le (by positivity)
          (pow_le_pow_left₀ hu.le hs _)) measureReal_nonneg
      _ ≤ _ := by rw [← mul_div_assoc, mul_comm _ s, mul_div_assoc, mul_comm s]; linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (u/r) (by norm_num : (1:ℝ) < 2)
  have hscale := ((div_lt_iff₀ hr).mp hn).le
  clear hn
  induction n generalizing r with
  | zero =>
    rw [pow_zero, one_mul] at hscale
    exact hlarge r hscale
  | succ n ih =>
    by_cases h : u ≤ r
    · exact hlarge r h
    have hr' : 0 < 2*r := by positivity
    rw [pow_succ, mul_assoc] at hscale
    have hih := ih hr' hscale
    have hsmall := hm (2*r) hr' (by linarith)
    have hm4 : μ.real {x | ρ x ≤ 2*r} / r^2 ≤ 4*η := by
      calc
        _ = 4 * (μ.real {x | ρ x ≤ 2*r} / (2*r)^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsmall.le (by norm_num)
    exact (majorant_step hρ hr).trans (by linarith only [hm4, hih])

theorem majorant_tendsto_zero (hρ : Measurable ρ)
    (hdens : Tendsto (fun t : ℝ => μ.real {x | ρ x ≤ t} / t^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => ∫ x, majorant ρ r x ∂μ) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hη : 0 < ε / 16 := by positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hdens (ε / 16) hη
  let u := δ / 2
  have hu : 0 < u := by unfold u; positivity
  have hm : ∀ t : ℝ, 0 < t → t < 2*u → μ.real {x | ρ x ≤ t} / t^2 < ε / 16 := by
    intro t ht htu
    have htd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      unfold u at htu
      linarith
    have h := hd ht htd
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have ht : Tendsto (fun r : ℝ => (μ.real univ / u^3) * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (tendsto_id.const_mul (μ.real univ / u^3)) : 
      Tendsto (fun r : ℝ => (μ.real univ / u^3) * r) (𝓝[>] 0)
        (𝓝 ((μ.real univ / u^3) * 0)))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds (half_pos hε))] with r hr he
  have hn : 0 ≤ ∫ x, majorant ρ r x ∂μ := integral_nonneg (majorant_nonneg hr)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (majorant_linear_bound hρ hη hu hm hr).trans_lt (by linarith)

omit [MeasurableSpace X] in
/-- Combine the near and far bounds in (5.5). -/
lemma bound_by_majorant {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (x : X)
    {y : ℝ} (hnear : ρ x ≤ 2*r → |y| ≤ C / r^2)
    (hfar : 2*r < ρ x → |y| ≤ C*r / (ρ x)^3) :
    |y| ≤ (8*C) * majorant ρ r x := by
  by_cases hx : ρ x ≤ 2*r
  · have hmax : max r (ρ x) ≤ 2*r := max_le (by linarith) hx
    refine (hnear hx).trans ?_
    calc
      _ = 8*C * (r / (2*r)^3) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hr.le (pow_pos (lt_of_lt_of_le hr (le_max_left _ _)) _)
          (pow_le_pow_left₀ (hr.le.trans (le_max_left _ _)) hmax _)) (by positivity)
  · have hx' := lt_of_not_ge hx
    refine (hfar hx').trans ?_
    have hrho : r < ρ x := by linarith
    unfold majorant
    rw [max_eq_right hrho.le, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg hr.le (pow_nonneg (hr.trans hrho).le _))

/-- The difference of averages contributes o(1) in L¹(μ) at any point
where the quadratic density of μ vanishes. -/
theorem off_plane_L1 (hρ : Measurable ρ)
    (hdens : Tendsto (fun t : ℝ => μ.real {x | ρ x ≤ t} / t^2) (𝓝[>] 0) (𝓝 0))
    {f : ℝ → X → ℝ} (hf : ∀ r, 0 < r → Measurable (f r))
    {C : ℝ} (hC : 0 ≤ C)
    (hnear : ∀ r, 0 < r → ∀ x, ρ x ≤ 2*r → |f r x| ≤ C / r^2)
    (hfar : ∀ r, 0 < r → ∀ x, 2*r < ρ x → |f r x| ≤ C*r / (ρ x)^3) :
    (∀ r, 0 < r → Integrable (f r) μ) ∧
    Tendsto (fun r => ∫ x, |f r x| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hbound (r : ℝ) (hr : 0 < r) (x : X) :
      ‖f r x‖ ≤ (8*C) * majorant ρ r x := by
    rw [Real.norm_eq_abs]
    exact bound_by_majorant hr hC x (hnear r hr x) (hfar r hr x)
  have hInt (r : ℝ) (hr : 0 < r) : Integrable (f r) μ :=
    ((majorant_integrable hρ hr).const_mul (8*C)).mono'
      (hf r hr).aestronglyMeasurable (Eventually.of_forall (hbound r hr))
  refine ⟨hInt, ?_⟩
  have ht := (majorant_tendsto_zero hρ hdens).const_mul (8*C)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun r => integral_nonneg fun x => abs_nonneg _)
    ?_ ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← integral_const_mul]
  apply integral_mono (hInt r hr).abs ((majorant_integrable hρ hr).const_mul _)
  intro x
  exact (Real.norm_eq_abs _).symm.le.trans (hbound r hr x)

open Metric
open scoped MeasureTheory

/-- Besicovitch differentiation for the singular part relative to a plane
whose induced area measure is normalized to give a disk of radius t mass t². -/
theorem singular_quadratic_density [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X]
    {σ : Measure X} [IsLocallyFiniteMeasure σ] (hsing : μ ⟂ₘ σ)
    (harea : ∀ᵐ a ∂σ, ∀ t : ℝ, 0 < t → σ.real (closedBall a t) = t^2) :
    ∀ᵐ a ∂σ, Tendsto (fun t : ℝ => μ.real (closedBall a t) / t^2) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ σ,
    (Measure.rnDeriv_eq_zero μ σ).mpr hsing, harea] with a ha hzero hball
  change μ.rnDeriv σ a = 0 at hzero
  rw [hzero] at ha
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ha
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  simp only [Function.comp_apply, ENNReal.toReal_div]
  exact congrArg (fun y => μ.real (closedBall a t) / y) (hball t ht')

/-- Off-plane term of Lemma 5.1 from singularity and the two pointwise
kernel estimates. The measure μ is the finite restriction of μ₁, and σ
is the reference measure supported on the plane. -/
theorem off_plane_ae [MetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [HasBesicovitchCovering X]
    {σ : Measure X} [IsLocallyFiniteMeasure σ] (hsing : μ ⟂ₘ σ)
    (harea : ∀ᵐ a ∂σ, ∀ t : ℝ, 0 < t → σ.real (closedBall a t) = t^2)
    {H : X → ℝ → X → ℝ} (hH : ∀ a r, 0 < r → Measurable (H a r))
    {C : ℝ} (hC : 0 ≤ C)
    (hnear : ∀ a r, 0 < r → ∀ x, dist x a ≤ 2*r →
      |H a r x - H a (r/2) x| ≤ C / r^2)
    (hfar : ∀ a r, 0 < r → ∀ x, 2*r < dist x a →
      |H a r x - H a (r/2) x| ≤ C*r / (dist x a)^3) :
    ∀ᵐ a ∂σ, Tendsto (fun r => ∫ x, |H a r x - H a (r/2) x| ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [singular_quadratic_density hsing harea] with a ha
  exact (off_plane_L1 (ρ := fun x => dist x a) (continuous_id.dist continuous_const).measurable
    ha (f := fun r x => H a r x - H a (r/2) x)
    (fun r hr => (hH a r hr).sub (hH a _ (half_pos hr)))
    hC (hnear a) (hfar a)).2

end OffPlane


/-! ## Axial measure in Lemma 5.1

Here q(x) is squared distance to the center on the plane. The variable
t is squared radius. The substitution u = s/(q+s) transforms the mass
formula in (5.4) into an integral over the fixed interval (0,1). -/
section Axial
variable [IsFiniteMeasure μ] {q : X → ℝ}

def massRatio (μ : Measure X) (q : X → ℝ) (t : ℝ) := μ.real {x | q x ≤ t} / t

lemma axial_integral_identity (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    {s : ℝ} (hs : 0 < s) :
    (∫ x, s / (q x + s)^2 ∂μ) =
      ∫ u in Ioo (0:ℝ) 1, 2*(1-u) * massRatio μ q (s*((1-u)/u)) := by
  let g := fun x => s / (q x + s)
  have hg : Measurable g := measurable_const.div (hq.add measurable_const)
  let F := fun (x : X) (u : ℝ) => (Iic (g x)).indicator (fun v => 2 / s * v) u
  have hFI : Integrable (Function.uncurry F)
      (μ.prod (volume.restrict (Ioo (0:ℝ) 1))) := by
    have h1 : Integrable (fun u : ℝ => 2 / s * u) (volume.restrict (Ioo 0 1)) :=
      ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have h2 := ((integrable_const (μ := μ) (1:ℝ)).mul_prod h1).indicator
      (measurableSet_le (measurable_snd (α := X)) (hg.comp measurable_fst))
    convert h2 using 1
    ext p
    simp only [Function.uncurry, F, indicator, mem_Iic, mem_ofPred_eq, Function.comp_apply, one_mul]
  have hfirst (x : X) :
      (∫ u in Ioo (0:ℝ) 1, F x u) = s / (q x + s)^2 := by
    have hpos := add_pos_of_nonneg_of_pos (hq0 x) hs
    have gx : 0 < g x := div_pos hs hpos
    have gx' : g x ≤ 1 := (div_le_one hpos).mpr (le_add_of_nonneg_left (hq0 x))
    have hi : Iic (g x) ∩ Ioc 0 1 = Ioc 0 (g x) := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2, h.1, h.2.trans gx'⟩⟩
    unfold F
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, hi, integral_const_mul,
        ← intervalIntegral.integral_of_le gx.le, integral_id]
    unfold g
    field_simp
    ring
  simp_rw [← hfirst]
  rw [integral_integral_swap hFI]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hu0 := hu.1
  have hu1 := sub_pos.mpr hu.2
  let t := s*((1-u)/u)
  have heq : (fun x => F x u) = ({x | q x ≤ t}).indicator (fun _ => 2 / s * u) := by
    ext x
    have hiff : u ∈ Iic (g x) ↔ x ∈ {x | q x ≤ t} := by
      change u ≤ s/(q x+s) ↔ q x ≤ s*((1-u)/u)
      rw [le_div_iff₀ (add_pos_of_nonneg_of_pos (hq0 x) hs), ← mul_div_assoc, le_div_iff₀ hu0]
      constructor <;> intro h <;> linarith
    simp only [F, indicator, hiff]
  change (∫ x, F x u ∂μ) = 2*(1-u) * massRatio μ q t
  rw [heq, integral_indicator_const _ (measurableSet_le hq measurable_const), smul_eq_mul]
  unfold massRatio
  generalize μ.real {x | q x ≤ t} = m
  unfold t
  field_simp

lemma massRatio_bounded {θ : ℝ}
    (hdens : Tendsto (massRatio μ q) (𝓝[>] 0) (𝓝 θ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ‖massRatio μ q t‖ ≤ M := by
  obtain ⟨δ, hδ, hh⟩ := Metric.tendsto_nhdsWithin_nhds.mp hdens 1 zero_lt_one
  refine ⟨max (1+|θ|) (μ.real univ / δ), le_max_of_le_left (by positivity), ?_⟩
  intro t ht
  by_cases h : t < δ
  · have h' := hh ht (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
    apply le_max_of_le_left
    rw [← dist_zero_right]
    exact (dist_triangle _ θ 0).trans (add_le_add h'.le (by simp))
  · apply le_max_of_le_right
    unfold massRatio
    rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg ht.le)]
    exact div_le_div₀ measureReal_nonneg (measureReal_mono (μ := μ) (subset_univ _)) hδ (le_of_not_gt h)

/-- Axial derivative limit (5.4), proved by Fubini and dominated convergence. -/
theorem axial_derivative_limit (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    {θ : ℝ} (hdens : Tendsto (massRatio μ q) (𝓝[>] 0) (𝓝 θ)) :
    Tendsto (fun s => ∫ x, s / (q x + s)^2 ∂μ) (𝓝[>] 0) (𝓝 θ) := by
  obtain ⟨M, hM, hm⟩ := massRatio_bounded hdens
  have hmeas : Measurable (massRatio μ q) := by
    have hmon : Monotone (fun t => μ.real {x | q x ≤ t}) := by
      intro t u h
      exact measureReal_mono (fun x hx => le_trans hx h)
    exact hmon.measurable.div measurable_id
  let F := fun (s u : ℝ) => 2*(1-u) * massRatio μ q (s*((1-u)/u))
  have hsum : (∫ u in Ioo (0:ℝ) 1, 2*(1-u) * θ) = θ := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const, integral_const_mul,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((show Continuous (fun t : ℝ => t) from continuous_id).intervalIntegrable _ _), integral_id,
        intervalIntegral.integral_const]
    norm_num
  have hlim : Tendsto (fun s => ∫ u in Ioo (0:ℝ) 1, F s u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioo (0:ℝ) 1, 2*(1-u) * θ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2*M) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards with s
      exact (measurable_const.mul (measurable_const.sub measurable_id) |>.mul
        (hmeas.comp (measurable_const.mul
          ((measurable_const.sub measurable_id).div measurable_id)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      have hpos := div_pos (sub_pos.mpr hu.2) hu.1
      unfold F
      rw [norm_mul]
      apply mul_le_mul _ (hm _ (mul_pos hs hpos)) (norm_nonneg _) (by norm_num)
      rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hu.2).le)]
      linarith [hu.1]
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      have hpos := div_pos (sub_pos.mpr hu.2) hu.1
      have ht : Tendsto (fun s : ℝ => s*((1-u)/u)) (𝓝[>] 0) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_, ?_⟩
        · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
            ((tendsto_id (x := (𝓝 (0:ℝ)))).mul_const ((1-u)/u)))
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact mul_pos hs hpos
      exact (hdens.comp ht).const_mul _
  rw [hsum] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (axial_integral_identity hq hq0 hs).symm

def axial (μ : Measure X) (q : X → ℝ) (s : ℝ) := ∫ x, (q x + s)⁻¹ ∂μ

/-- Differentiate the potential at positive squared radius under the integral. -/
theorem hasDerivAt_axial (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (axial μ q) (∫ x, -1 / (q x + s)^2 ∂μ) s := by
  let F := fun (t : ℝ) (x : X) => (q x + t)⁻¹
  let G := fun (t : ℝ) (x : X) => -1 / (q x + t)^2
  have hmeas (t : ℝ) : Measurable (F t) := (hq.add measurable_const).inv
  have hbound (t : ℝ) (ht : t ∈ Metric.ball s (s/2)) (x : X) : s/2 < q x + t := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    linarith [hq0 x]
  have hInt : Integrable (F s) μ := by
    apply (integrable_const (s⁻¹)).mono' (hmeas s).aestronglyMeasurable
    filter_upwards with x
    unfold F
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (hq0 x) hs.le))]
    exact one_div_le_one_div_of_le hs (le_add_of_nonneg_left (hq0 x)) |>.trans_eq
      (by rw [one_div]) |>.trans' (by rw [one_div])
  have hG : Measurable (G s) := measurable_const.div ((hq.add measurable_const).pow_const 2)
  have hp : 0 < s/2 := half_pos hs
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => 1 / (s/2)^2)
    (Metric.ball_mem_nhds s hp) (Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable) hInt
    hG.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards with x
    intro t ht
    unfold G
    rw [neg_div, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ 1/(q x+t)^2)]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hp.le (hbound t ht x).le _)
  · filter_upwards with x
    intro t ht
    exact ((hasDerivAt_id' t).const_add (q x)).inv (hp.trans (hbound t ht x)).ne'

/-- Cauchy's mean value theorem with comparison function log converts the
axial derivative limit into the limit of individual increments. -/
theorem axial_increment (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    {θ : ℝ} (hdens : Tendsto (massRatio μ q) (𝓝[>] 0) (𝓝 θ)) :
    Tendsto (fun s : ℝ => axial μ q (s/4) - axial μ q s)
      (𝓝[>] 0) (𝓝 (θ * Real.log 4)) := by
  have hl := (axial_derivative_limit hq hq0 hdens).mul_const (Real.log 4)
  refine Metric.tendsto_nhdsWithin_nhds.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl ε hε
  refine ⟨δ,hδ,?_⟩
  intro s hs hsd
  change 0 < s at hs
  have hp : 0 < s/4 := by positivity
  obtain ⟨t, ht, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (axial μ q) (fun t => ∫ x, -1 / (q x + t)^2 ∂μ)
    (by linarith : s/4 < s)
    (fun u hu => (hasDerivAt_axial hq hq0 (hp.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => hasDerivAt_axial hq hq0 (hp.trans hu.1)) Real.log (fun u => u⁻¹)
    (fun u hu => (Real.continuousAt_log (hp.trans_le hu.1).ne').continuousWithinAt)
    (fun u hu => Real.hasDerivAt_log (hp.trans hu.1).ne')
  have ht0 := hp.trans ht.1
  rw [Real.log_div hs.ne' (by norm_num : (4:ℝ) ≠ 0), sub_sub_cancel] at h
  have haux : (∫ x, t / (q x + t)^2 ∂μ) =
      -t * (∫ x, -1 / (q x + t)^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have heq : axial μ q (s/4) - axial μ q s =
      (∫ x, t / (q x + t)^2 ∂μ) * Real.log 4 := by
    rw [haux]
    field_simp at h
    simp only [neg_div] at *
    linarith
  rw [heq]
  apply hh ht0
  rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
  rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hsd
  exact ht.2.trans hsd

end Axial

section Increments

open Metric
open scoped MeasureTheory

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [HasBesicovitchCovering X] {σ : Measure X} [IsLocallyFiniteMeasure σ]
  {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]

/-- Besicovitch differentiation in squared-radius coordinates. -/
theorem axial_density (μ₀ : Measure X) [IsFiniteMeasure μ₀]
    (harea : ∀ᵐ a ∂σ, ∀ t : ℝ, 0 < t → σ.real (closedBall a t) = t^2) :
    ∀ᵐ a ∂σ, Tendsto (massRatio μ₀ (fun x => dist x a ^ 2))
      (𝓝[>] 0) (𝓝 (μ₀.rnDeriv σ a).toReal) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ₀ σ, Measure.rnDeriv_lt_top μ₀ σ,
    harea] with a ha ht hball
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.continuousWithinAt
        (x := 0) (s := Ioi (0:ℝ))).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t h
      exact Real.sqrt_pos.mpr h
  refine ((ENNReal.tendsto_toReal ht.ne).comp (ha.comp hsqrt)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  change 0 < t at h
  have heq : {x | dist x a ^ 2 ≤ t} = closedBall a (Real.sqrt t) := by
    ext x
    exact (Real.le_sqrt dist_nonneg h.le).symm
  simp only [Function.comp_apply, ENNReal.toReal_div, massRatio, heq]
  change μ₀.real _ / σ.real _ = _
  rw [hball _ (Real.sqrt_pos.mpr h), Real.sq_sqrt h.le]

/-- A measurable parameterization of the averaged kernels at a sequence
of shrinking relative apertures. The index m identifies the aperture. -/
structure KernelFamily (μ₁ : Measure X) where
  H : ℕ → X → ℝ → X → ℝ
  C : ℕ → ℝ
  nonneg : ∀ m, 0 ≤ C m
  measurable : ∀ m a r, 0 < r → Measurable (H m a r)
  integrable : ∀ m a r, 0 < r → Integrable (H m a r) μ₁
  near : ∀ m a r, 0 < r → ∀ x, dist x a ≤ 2*r →
    |H m a r x - H m a (r/2) x| ≤ C m / r^2
  far : ∀ m a r, 0 < r → ∀ x, 2*r < dist x a →
    |H m a r x - H m a (r/2) x| ≤ C m * r / (dist x a)^3

def radius (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

lemma radius_next (n : ℕ) : radius (n+1) = radius n / 2 := by
  unfold radius
  rw [pow_succ]
  ring

lemma radius_limit : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall radius_pos⟩

/-- Passage from the absolute L¹ estimate to the signed difference of
the off-plane averages, simultaneously for every aperture in the family. -/
theorem off_plane_dyadic (K : KernelFamily μ₁) (hsing : μ₁ ⟂ₘ σ)
    (harea : ∀ᵐ a ∂σ, ∀ t : ℝ, 0 < t → σ.real (closedBall a t) = t^2) :
    ∀ᵐ a ∂σ, ∀ m, Tendsto (fun n =>
      (∫ x, K.H m a (radius (n+1)) x ∂μ₁) - ∫ x, K.H m a (radius n) x ∂μ₁)
      atTop (𝓝 0) := by
  refine ae_all_iff.mpr fun m => ?_
  filter_upwards [off_plane_ae hsing harea (K.measurable m) (K.nonneg m)
    (K.near m) (K.far m)] with a ha
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (ha.comp radius_limit)
  simp only [Function.comp_apply, radius_next]
  have h := radius_pos n
  rw [norm_sub_rev, ← integral_sub (K.integrable m a _ h) (K.integrable m a _ (half_pos h))]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ₁)
    (fun x => K.H m a (radius n) x - K.H m a (radius n / 2) x)

/-- Recover individual increments from the averaged estimates, rather than
just a Cesàro average of increments. The approximation is uniform only in n
on a tail that may depend on the point and aperture. -/
theorem increments_from_averages {Ω : Set X} {u : ℕ → X → ℝ}
    (K : KernelFamily μ₁) (hsing : μ₁ ⟂ₘ σ)
    (harea : ∀ᵐ a ∂σ, ∀ t : ℝ, 0 < t → σ.real (closedBall a t) = t^2)
    (havg : ∀ᵐ a ∂σ.restrict Ω, ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (h : ℝ → ℝ), ContinuousAt h 0 ∧ ∀ᶠ n in atTop,
        |u n a - (h (radius n) + axial μ₀ (fun x => dist x a ^ 2) (radius n ^ 2) +
          ∫ x, K.H m a (radius n) x ∂μ₁)| ≤ ε) :
    ∀ᵐ a ∂σ.restrict Ω, Tendsto (fun n => u (n+1) a - u n a) atTop
      (𝓝 ((μ₀.rnDeriv σ a).toReal * Real.log 4)) := by
  filter_upwards [havg, ae_restrict_of_ae (axial_density μ₀ harea),
    ae_restrict_of_ae (off_plane_dyadic K hsing harea)] with a hav hax hoff
  have hr := tendsto_nhdsWithin_iff.mp radius_limit |>.1
  have hs : Tendsto (fun n => radius n ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      pow_pos (radius_pos n) 2⟩
    simpa using hr.pow 2
  have hax' := (axial_increment (q := fun x => dist x a ^ 2) ((continuous_id.dist continuous_const).pow 2).measurable
    (fun x => sq_nonneg _) hax).comp hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨m,h,hc,hh⟩ := hav (ε/4) (by positivity)
  have hl := hc.tendsto.comp hr
  have hlim := ((((hl.comp (tendsto_add_atTop_nat 1)).sub hl).add hax').add (hoff m))
  rw [sub_self, zero_add, add_zero] at hlim
  filter_upwards [hh, (tendsto_add_atTop_nat 1).eventually hh,
    Metric.tendsto_nhds.mp hlim (ε/2) (by positivity)] with n h0 h1 he
  simp only [Function.comp_apply, Real.dist_eq] at he
  have hs' : radius n ^ 2 / 4 = radius (n+1)^2 := by rw [radius_next]; ring
  rw [hs'] at he
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at he
  rw [abs_le] at h0 h1
  constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,he.1,he.2]

end Increments

section LowerBound

open Metric
variable [MetricSpace X] [BorelSpace X] {σ : Measure X}

/-- The pushforward of normalized area in a disk under squared distance is
Lebesgue measure on the interval of squared radii. -/
theorem squared_distance_disk {a : X} {d : ℝ} (hd : 0 < d)
    (harea : ∀ r, 0 ≤ r → σ (closedBall a r) = ENNReal.ofReal (r^2)) :
    (σ.restrict (closedBall a d)).map (fun x => dist x a ^ 2) =
      volume.restrict (Icc 0 (d^2)) := by
  have hfinite : σ (closedBall a d) < ∞ := (harea d hd.le).trans_lt ENNReal.ofReal_lt_top
  have : IsFiniteMeasure (σ.restrict (closedBall a d)) := isFiniteMeasure_restrict.mpr hfinite.ne
  have hq : Measurable (fun x => dist x a ^ 2) :=
    ((continuous_id.dist continuous_const).pow 2).measurable
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply hq measurableSet_Iic, Measure.restrict_apply (hq measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  have hi : Iic t ∩ Icc (0:ℝ) (d^2) = Icc 0 (min t (d^2)) := by
    ext y
    simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff, and_left_comm]
  rw [hi, Real.volume_Icc, sub_zero]
  by_cases ht : 0 ≤ t
  · have hmin := le_min ht (sq_nonneg d)
    have heq : (fun x => dist x a ^ 2) ⁻¹' Iic t ∩ closedBall a d =
        closedBall a (Real.sqrt (min t (d^2))) := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_closedBall,
        Real.le_sqrt dist_nonneg hmin, le_min_iff, sq_le_sq₀ dist_nonneg hd.le]
    rw [heq, harea _ (Real.sqrt_nonneg _), Real.sq_sqrt hmin]
  · have he : (fun x => dist x a ^ 2) ⁻¹' Iic t = ∅ := by
      ext x
      exact iff_false_intro (fun hx => ht ((sq_nonneg _).trans hx))
    rw [he, empty_inter, measure_empty, ENNReal.ofReal_of_nonpos
      ((min_le_left _ _).trans (le_of_not_ge ht))]

theorem disk_potential {a : X} {d s : ℝ} (hd : 0 < d) (hs : 0 < s)
    (harea : ∀ r, 0 ≤ r → σ (closedBall a r) = ENNReal.ofReal (r^2)) :
    (∫ x in closedBall a d, (dist x a ^ 2 + s)⁻¹ ∂σ) =
      Real.log ((d^2 + s)/s) := by
  have hq : Measurable (fun x => dist x a ^ 2) :=
    ((continuous_id.dist continuous_const).pow 2).measurable
  have hf : Measurable (fun t : ℝ => (t+s)⁻¹) := (measurable_id.add measurable_const).inv
  rw [← integral_map hq.aemeasurable hf.aestronglyMeasurable,
    squared_distance_disk hd harea, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (sq_nonneg d),
    intervalIntegral.integral_comp_add_right (fun x => x⁻¹), zero_add,
    integral_inv_of_pos hs (by positivity)]

omit [MetricSpace X] [BorelSpace X] in
theorem density_dominates {Ω B : Set X} (hB : B ⊆ Ω)
    {c : ℝ} (hθ : ∀ᵐ a ∂σ.restrict Ω, c ≤ (μ.rnDeriv σ a).toReal) :
    ENNReal.ofReal c • σ.restrict B ≤ μ := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hA]
  calc
    _ = ∫⁻ _ in A ∩ B, ENNReal.ofReal c ∂σ := by
      rw [setLIntegral_const]
    _ ≤ ∫⁻ x in A ∩ B, μ.rnDeriv σ x ∂σ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (inter_subset_right.trans hB) hθ]
        with a ha
      exact (ENNReal.ofReal_le_ofReal ha).trans ENNReal.ofReal_toReal_le
    _ ≤ μ (A ∩ B) := Measure.setLIntegral_rnDeriv_le _
    _ ≤ μ A := measure_mono inter_subset_left

/-- The pointwise lower bound on a subdisk, with the sharp coefficient c. -/
theorem axial_lower_bound [IsFiniteMeasure μ] {Ω : Set X} {a : X} {c d s : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hs : 0 < s) (hsub : closedBall a d ⊆ Ω)
    (harea : ∀ r, 0 ≤ r → σ (closedBall a r) = ENNReal.ofReal (r^2))
    (hθ : ∀ᵐ x ∂σ.restrict Ω, c ≤ (μ.rnDeriv σ x).toReal) :
    c * (Real.log (d^2) - Real.log s) ≤ axial μ (fun x => dist x a ^ 2) s := by
  have hf : Integrable (fun x => (dist x a ^ 2 + s)⁻¹) μ := by
    have hq : Measurable (fun x => dist x a ^ 2) :=
      ((continuous_id.dist continuous_const).pow 2).measurable
    apply (integrable_const (s⁻¹)).mono' (hq.add measurable_const).inv.aestronglyMeasurable
    filter_upwards with x
    change ‖(dist x a ^ 2 + s)⁻¹‖ ≤ s⁻¹
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (dist x a ^ 2 + s)⁻¹)]
    simpa only [one_div] using one_div_le_one_div_of_le hs
      (le_add_of_nonneg_left (sq_nonneg (dist x a)))
  have hle := integral_mono_measure (density_dominates hsub hθ)
    (Eventually.of_forall (fun x => (by positivity : 0 ≤ (dist x a ^ 2 + s)⁻¹))) hf
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul,
    disk_potential hd hs harea] at hle
  refine le_trans ?_ hle
  rw [Real.log_div (by positivity) hs.ne']
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right
    (Real.log_le_log (by positivity) (le_add_of_nonneg_right hs.le)) _) hc.le

end LowerBound

section Combined

open Metric
open scoped MeasureTheory

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [HasBesicovitchCovering X] {σ : Measure X} [IsLocallyFiniteMeasure σ]
  {μ₀ μ₁ : Measure X} [IsFiniteMeasure μ₀] [IsFiniteMeasure μ₁]

/-- Dyadic normalization of the logarithmic scale. -/
lemma log_radius_sq (n : ℕ) : Real.log (radius n ^ 2) = -(n:ℝ) * Real.log 4 := by
  have hs : radius n ^ 2 = ((4:ℝ)⁻¹)^n := by
    rw [radius, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [hs, Real.log_pow, Real.log_inv]
  ring

/-- The dyadic part of Section 5, starting at the averaged Riesz formula.
The kernel estimates are packaged in K. The hypothesis havg is the
comparison of the center value with the sum of the harmonic term, axial
potential and averaged off-plane potential. It does not impose any limit
or increment estimate on b. The compact inner disk D is contained in the
plane and Ω is a neighborhood. The measure σ is normalized plane area. -/
theorem common_compact_tail_from_riesz
    {S Ω D : Set X} (hS : IsCompact S) (hD : IsCompact D) (hΩ : MeasurableSet Ω)
    {L : ℝ} (hL : 0 < L) (hsub : ∀ a ∈ D, closedBall a L ⊆ Ω)
    (harea : ∀ᵐ a ∂σ, ∀ t : ℝ, 0 < t → σ.real (closedBall a t) = t^2)
    (hareaD : ∀ a ∈ D, ∀ t : ℝ, 0 ≤ t → σ (closedBall a t) = ENNReal.ofReal (t^2))
    {b d k : ℕ → X → ℝ}
    (hb : ∀ n a, 0 < b n a) (hcont : ∀ n, Continuous (b n))
    (hd : ∀ n a, (d n a)^2 ≤ b n a)
    (hdiv : ¬ Summable (fun n => Real.sqrt (∫ a in D, (d n a)^2 ∂σ)))
    (hout : ∀ a ∉ S, ∃ j : ℝ, 0 < j ∧
      Tendsto (fun n : ℕ => (4:ℝ)^n * b n a) atTop (𝓝 j))
    (hreflect : ∀ n a, 0 ≤ k (n+1) a - k n a ∧
      k (n+1) a - k n a ≤ Real.log (b n a / b (n+1) a))
    (K : KernelFamily μ₁) (hsing : μ₁ ⟂ₘ σ)
    (hK : ∀ m a r, 0 < r → ∀ x, 0 ≤ K.H m a r x)
    (h : X → ℝ → ℝ) (hh : ContinuousOn (Function.uncurry h) (Ω ×ˢ Icc (-1) 1))
    (havg : ∀ η : ℝ, 0 < η → ∃ m : ℕ, ∀ᶠ n in atTop, ∀ a ∈ Ω,
        |-Real.log (b n a) - (h a (radius n) +
          axial μ₀ (fun x => dist x a ^ 2) (radius n ^ 2) +
          ∫ x, K.H m a (radius n) x ∂μ₁)| ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : Set X) (N : ℕ), IsCompact E ∧ E ⊆ S ∧ 0 < σ E ∧
      ∀ a ∈ E, ∀ n ≥ N, Real.exp (-ε) * b n a ≤ b (n+1) a ∧
        0 ≤ k (n+1) a - k n a ∧ k (n+1) a - k n a ≤ ε := by
  have hsub' : D ⊆ Ω := fun a ha => hsub a ha (mem_closedBall_self hL.le)
  have hac (a : X) (ha : a ∈ Ω) : ContinuousAt (h a) 0 := by
    have hca : ContinuousOn (h a) (Icc (-1) 1) :=
      hh.comp (f := fun t => (a,t)) (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨ha,ht⟩)
    exact hca.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  refine common_compact_tail (Ω := Ω) (θ := fun a => (μ₀.rnDeriv σ a).toReal)
    hS hD.measure_lt_top hb hcont hd hdiv ?_ ?_ hout hreflect hε
  · intro c hc hθ
    obtain ⟨A,hA⟩ := (hD.prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).bddBelow_image
      (hh.mono (prod_mono hsub' (Subset.refl _)))
    obtain ⟨m,hm⟩ := havg 1 zero_lt_one
    refine ⟨1 - A - c * Real.log (L^2), ?_⟩
    filter_upwards [hm] with n hn
    intro a ha
    have hr : radius n ∈ Icc (-1:ℝ) 1 :=
      ⟨(by linarith [radius_pos n]), pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hha : A ≤ h a (radius n) := hA (mem_image_of_mem _ (show
      (a,radius n) ∈ D ×ˢ Icc (-1:ℝ) 1 from ⟨ha,hr⟩))
    have hax := axial_lower_bound hc hL (pow_pos (radius_pos n) 2)
      (hsub a ha) (hareaD a ha) hθ
    rw [log_radius_sq] at hax
    have hrem : 0 ≤ ∫ x, K.H m a (radius n) x ∂μ₁ :=
      integral_nonneg (hK m a _ (radius_pos n))
    have hdiff := (abs_le.mp (hn a (hsub' ha))).1
    linarith only [hha, hax, hrem, hdiff]
  · have hlim := increments_from_averages (Ω := Ω) (μ₀ := μ₀)
      (u := fun n a => -Real.log (b n a)) K hsing harea (by
        filter_upwards [ae_restrict_mem (μ := σ) hΩ] with a ha
        intro η hη
        obtain ⟨m,hm⟩ := havg η hη
        exact ⟨m, h a, hac a ha, hm.mono fun n hn => hn a ha⟩)
    filter_upwards [hlim] with a ha
    exact ha.congr' (Eventually.of_forall fun n => by ring)

end Combined

section KernelGeometry

/-- Scalar estimate for two inverse squares at comparable distances from
the pole. No differentiability of the distance is needed. -/
theorem inverse_square_change {ρ r u v : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hu : ρ/2 ≤ u) (hv : ρ/2 ≤ v) (hdiff : |u-v| ≤ 2*r) :
    |1/u^2 - 1/v^2| ≤ 32*r / ρ^3 := by
  have h₁ := (half_pos hρ).trans_le hu
  have h₂ := (half_pos hρ).trans_le hv
  have hi : 1 / u ≤ 2 / ρ := by rw [div_le_div_iff₀ h₁ hρ]; linarith
  have hj : 1 / v ≤ 2 / ρ := by rw [div_le_div_iff₀ h₂ hρ]; linarith
  calc
    _ = |u-v| * (1/u) * (1/v) * (1/u + 1/v) := by
      rw [show 1/u^2 - 1/v^2 = -(u-v) * (1/u) * (1/v) * (1/u + 1/v) by
        field_simp; ring, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 1/u), abs_of_pos (by positivity : 0 < 1/v),
        abs_of_pos (by positivity : 0 < 1/u + 1/v)]
    _ ≤ (2*r) * (2/ρ) * (2/ρ) * (2/ρ + 2/ρ) := by
      apply mul_le_mul _ (add_le_add hi hj) (by positivity) (by positivity)
      apply mul_le_mul _ hj (by positivity) (by positivity)
      exact mul_le_mul hdiff hi (by positivity) (by positivity)
    _ = _ := by ring

omit [MeasurableSpace X] in
/-- Far part of (5.5) once the harmonic mean value formula has identified
both averages with the values at the centers z and w. -/
theorem far_kernel_bound [MetricSpace X] {x a z w : X} {r : ℝ}
    (hr : 0 < r) (hfar : 2*r < dist x a)
    (hz : dist z a ≤ r) (hw : dist w a ≤ r/2) :
    |1 / dist x z ^ 2 - 1 / dist x w ^ 2| ≤ 32*r / dist x a ^ 3 := by
  apply inverse_square_change hr (by linarith)
  · linarith [dist_triangle x z a]
  · linarith [dist_triangle x w a]
  · have hzw := dist_triangle_right z w a
    rw [abs_le]
    constructor <;> linarith [dist_triangle x z w, dist_triangle x w z, dist_comm w z]

open Metric

/-- Uniform bound over a translated four-dimensional ball, proved by
layer cake at threshold R⁻². It is independent of the location of the pole. -/
theorem translated_ball_integral [MetricSpace X] [BorelSpace X]
    {x : X} {R V : ℝ} (hR : 0 < R) {A : Set X}
    (hfin : μ A < ∞) (hvol : μ.real A ≤ V * R^4)
    (hball : ∀ t : ℝ, 0 < t → μ (closedBall x t) < ∞ ∧
      μ.real (closedBall x t) ≤ V * t^4) :
    (∫ y in A, 1 / (dist y x)^2 ∂μ) ≤ 2*V*R^2 := by
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hfin.ne
  have hV : 0 ≤ V := nonneg_of_mul_nonneg_left
    (measureReal_nonneg.trans hvol) (by positivity : 0 < R^4)
  let f := fun y => 1 / (dist y x)^2
  by_cases hf : Integrable f (μ.restrict A)
  · let b := 1 / R^2
    have hb : 0 < b := by unfold b; positivity
    let g := fun t : ℝ => if t ≤ b then V * R^4 else V * t^(-2:ℝ)
    have he1 : EqOn g (fun _ => V*R^4) (Ioc 0 b) :=
      fun t ht => ite_eq_left ht.2
    have he2 : EqOn g (fun t => V*t^(-2:ℝ)) (Ioi b) :=
      fun t ht => ite_eq_right (not_le_of_gt ht)
    have hi1 : IntegrableOn g (Ioc 0 b) :=
      IntegrableOn.congr_fun (integrableOn_const measure_Ioc_lt_top.ne) he1.symm measurableSet_Ioc
    have hi2 : IntegrableOn g (Ioi b) :=
      IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hb).const_mul V)
        he2.symm measurableSet_Ioi
    have hi : IntegrableOn g (Ioi 0) := by
      rw [← Ioc_union_Ioi_eq_Ioi hb.le, integrableOn_union]
      exact ⟨hi1, hi2⟩
    have hnn : 0 ≤ᵐ[μ.restrict A] f :=
      Eventually.of_forall fun y => (by change 0 ≤ 1 / (dist y x)^2; positivity)
    change (∫ y, f y ∂μ.restrict A) ≤ _
    rw [hf.integral_eq_integral_meas_lt hnn]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun t => measureReal_nonneg)
      hi ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 0 < t at ht
      by_cases h : t ≤ b
      · rw [he1 ⟨ht, h⟩]
        refine (measureReal_mono (subset_univ _)).trans ?_
        rw [measureReal_restrict_apply_univ]
        exact hvol
      · rw [he2 (lt_of_not_ge h)]
        have hp := one_div_pos.mpr ht
        have hr := Real.sqrt_pos.mpr hp
        have hs : {y | t < f y} ⊆ closedBall x (Real.sqrt (1 / t)) := by
          intro y hy
          rw [mem_closedBall, Real.le_sqrt dist_nonneg hp.le]
          change t < 1 / (dist y x)^2 at hy
          by_cases hz : dist y x = 0
          · simpa [hz] using hp.le
          exact ((lt_div_iff₀ (sq_pos_of_ne_zero hz)).mp hy |> fun h' =>
            (le_div_iff₀ ht).mpr (by rw [mul_comm]; exact h'.le))
        have hμ := hball _ hr
        refine (measureReal_mono hs).trans ?_
        rw [measureReal_restrict_apply isClosed_closedBall.measurableSet]
        refine (measureReal_mono inter_subset_left hμ.1.ne).trans (hμ.2.trans ?_)
        change _ ≤ V * t^(-2:ℝ)
        rw [show (4:ℕ) = 2*2 by norm_num, pow_mul, Real.sq_sqrt hp.le,
          Real.rpow_neg ht.le, Real.rpow_two]
        exact le_of_eq (by ring)
    · rw [← Ioc_union_Ioi_eq_Ioi hb.le, setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi hi1 hi2, setIntegral_congr_fun measurableSet_Ioc he1,
        setIntegral_congr_fun measurableSet_Ioi he2, setIntegral_const, smul_eq_mul,
        Real.volume_real_Ioc_of_le hb.le, sub_zero, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hb]
      rw [show (-2:ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
      unfold b
      rw [one_div, inv_inv]
      exact le_of_eq (by field_simp; ring)
  · rw [integral_undef hf]
    positivity


/-- Normalized ball averages are bounded independently of the center. -/
def ballKernel [MetricSpace X] (ν : Measure X) (z : X) (R : ℝ) (x : X) : ℝ :=
  (∫ y in closedBall z R, 1 / (dist y x)^2 ∂ν) / ν.real (closedBall z R)

theorem ballKernel_bound [MetricSpace X] [BorelSpace X]
    {V R : ℝ} (hV : 0 < V) (hR : 0 < R)
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      μ (closedBall z t) < ∞ ∧ μ.real (closedBall z t) = V * t^4)
    (z x : X) : 0 ≤ ballKernel μ z R x ∧ ballKernel μ z R x ≤ 2 / R^2 := by
  unfold ballKernel
  constructor
  · exact div_nonneg (integral_nonneg (fun _ => by positivity)) measureReal_nonneg
  · have h := translated_ball_integral hR (hvol z _ hR).1 (hvol z _ hR).2.le
      (fun t ht => ⟨(hvol x t ht).1, (hvol x t ht).2.le⟩)
    rw [(hvol z _ hR).2, div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg R)).trans_eq (by ring)

/-- Near part of (5.5), with explicit constant 10/κ². -/
theorem near_kernel_bound [MetricSpace X] [BorelSpace X]
    {V r κ : ℝ} (hV : 0 < V) (hr : 0 < r) (hκ : 0 < κ)
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      μ (closedBall z t) < ∞ ∧ μ.real (closedBall z t) = V * t^4)
    (z w x : X) :
    |ballKernel μ z (κ*r) x - ballKernel μ w (κ*(r/2)) x| ≤ (10 / κ^2) / r^2 := by
  have h1 := ballKernel_bound hV (mul_pos hκ hr) hvol z x
  have h2 := ballKernel_bound hV (mul_pos hκ (half_pos hr)) hvol w x
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]
  exact (add_le_add h1.2 h2.2).trans_eq (by field_simp; ring)

/-- Construct the kernel family used by the combined theorem from actual
ball integrals. The mean value identity is an explicit analytic input. -/
def averagedFamily [MetricSpace X] [BorelSpace X] (μ₁ : Measure X) [IsFiniteMeasure μ₁]
    {V : ℝ} (hV : 0 < V)
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      μ (closedBall z t) < ∞ ∧ μ.real (closedBall z t) = V * t^4)
    (κ : ℕ → ℝ) (hκ : ∀ m, 0 < κ m)
    (z : X → ℝ → X) (hz : ∀ a r, 0 < r → dist (z a r) a ≤ r)
    (hm : ∀ m a r, 0 < r → Measurable (ballKernel μ (z a r) (κ m * r)))
    (hmean : ∀ m a r, 0 < r → ∀ x, 2*r < dist x a →
      ballKernel μ (z a r) (κ m * r) x = 1 / dist x (z a r)^2) :
    KernelFamily μ₁ where
  H m a r := ballKernel μ (z a r) (κ m * r)
  C m := max (10 / κ m ^ 2) 32
  nonneg _ := le_max_of_le_right (by norm_num)
  measurable := hm
  integrable m a r hr := by
    apply (integrable_const (2 / (κ m * r)^2)).mono' (hm m a r hr).aestronglyMeasurable
    filter_upwards with x
    have hb := ballKernel_bound hV (mul_pos (hκ m) hr) hvol (z a r) x
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  near m a r hr x _ := (near_kernel_bound hV hr (hκ m) hvol _ _ _).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  far m a r hr x hx := by
    rw [hmean m a r hr x hx, hmean m a _ (half_pos hr) x (by linarith)]
    exact (far_kernel_bound hr hx (hz a r hr) (hz a _ (half_pos hr))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
        (by positivity))

end KernelGeometry

end Hyponormal.Potential
