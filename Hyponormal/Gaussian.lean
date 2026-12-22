module

public import Hyponormal.Local
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Hyponormal.Averages
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Section 3. Heat estimates and the Laplace transform

The scalar heat kernel is the quadratic form of exp(-u X_a) evaluated at g.
For the Gaussian step we isolate the Fourier representation and the product
formula. For the Laplace step we isolate the spectral representation, prove
integrability on the product space, interchange the integrals and obtain the
actual L² bound used in the resolvent difference estimate.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace

namespace Hyponormal.Gaussian
open Correction

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def laplace (t : ℝ) (k : ℝ → α → ℝ) (p : ℝ × α) : ℝ :=
  p.1 * exp (-(t^2) * p.1) * k p.1 p.2

local notation "ν" => (volume.restrict (Ioi (0 : ℝ)))

/-- The exact value of the scalar majorant on the positive half-line. -/
lemma mass {t : ℝ} (ht : 0 < t) (m : ℝ) :
    (∫ u : ℝ in Ioi 0, exp (-(t^2) * u) * m^2) = (m/t)^2 := by
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_neg_of_pos (sq_pos_of_pos ht)), mul_zero, exp_zero]
  field_simp

/-- Fubini with integrability proved by the heat estimate. -/
theorem laplace_estimate [SFinite μ] {t : ℝ} (ht : 0 < t) (m : ℝ)
    (k : ℝ → α → ℝ) (hk : Measurable (Function.uncurry k))
    (hn : ∀ u, 0 < u → ∀ a, 0 ≤ k u a)
    (hheat : ∀ u, 0 < u → Integrable (k u) μ ∧ (∫ a, k u a ∂μ) ≤ m^2/u) :
    Integrable (fun a => ∫ u : ℝ in Ioi 0, laplace t k (u,a)) μ ∧
    (∫ a, (∫ u : ℝ in Ioi 0, laplace t k (u,a)) ∂μ) ≤ (m/t)^2 := by
  have hneg : -(t^2) < 0 := neg_neg_of_pos (sq_pos_of_pos ht)
  have hi : Integrable (fun u : ℝ => exp (-(t^2)*u) * m^2) ν :=
    (integrableOn_exp_mul_Ioi hneg 0).mul_const _
  have hf : AEStronglyMeasurable (laplace t k) ((ν).prod μ) :=
    ((measurable_fst.mul (Real.measurable_exp.comp (measurable_const.mul measurable_fst))).mul
      hk).aestronglyMeasurable
  have pos (u : ℝ) (hu : 0 < u) (a : α) : 0 ≤ laplace t k (u,a) :=
    mul_nonneg (mul_nonneg hu.le (exp_pos _).le) (hn u hu a)
  have inner (u : ℝ) (hu : 0 < u) :
      (∫ a, laplace t k (u,a) ∂μ) ≤ exp (-(t^2)*u) * m^2 := by
    simp only [laplace, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (hheat u hu).2
      (mul_nonneg hu.le (exp_pos _).le)).trans ?_
    exact le_of_eq (by field_simp)
  have hu : ∀ᵐ u ∂ν, 0 < u := ae_restrict_mem measurableSet_Ioi
  have hjoint : Integrable (laplace t k) ((ν).prod μ) := by
    apply (integrable_prod_iff hf).mpr
    refine ⟨hu.mono (fun u h => (hheat u h).1.const_mul (u * exp (-(t^2)*u))), ?_⟩
    apply hi.mono' hf.norm.integral_prod_right'
    filter_upwards [hu] with u h
    simp only [Real.norm_of_nonneg (pos u h _)]
    rw [Real.norm_of_nonneg (integral_nonneg (pos u h))]
    exact inner u h
  refine ⟨hjoint.integral_prod_right, ?_⟩
  rw [← integral_prod_symm _ hjoint, integral_prod _ hjoint, ← mass ht m]
  exact integral_mono_ae hjoint.integral_prod_left hi (hu.mono inner)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

/-- Passage to the exact operator-theoretic statement used in Averages. -/
theorem square_bound [SFinite μ] (A : α → Op) {t : ℝ} (ht : 0 < t)
    (k : H → ℝ → α → ℝ) (hk : ∀ g, Measurable (Function.uncurry (k g)))
    (hn : ∀ g u, 0 < u → ∀ a, 0 ≤ k g u a)
    (hheat : ∀ g u, 0 < u → Integrable (k g u) μ ∧ (∫ a, k g u a ∂μ) ≤ ‖g‖^2/u)
    (hm : ∀ g, AEStronglyMeasurable (fun a => resolvent (A a) ht g) μ)
    (hspectral : ∀ g a, ‖resolvent (A a) ht g‖^2 =
      ∫ u : ℝ in Ioi 0, laplace t (k g) (u,a)) : Average.SquareBound μ A ht := by
  intro g
  rw [memLp_two_iff_integrable_sq_norm (hm g)]
  simp_rw [hspectral]
  exact laplace_estimate ht ‖g‖ (k g) (hk g) (hn g) (hheat g)


/-- Two independent real Gaussians with variance 2u, times the Fourier
transform of exp(-τ|a|²) for planar measure dA/π. -/
def kernel (u τ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / (4 * π * u)) * exp (-(z.1^2 + z.2^2) / (4*u)) *
    (1 / τ * exp (-(z.1^2 + z.2^2) / (4*τ)))

lemma kernel_positive {u τ : ℝ} (hu : 0 < u) (ht : 0 < τ) (z : ℝ × ℝ) :
    0 < kernel u τ z := by unfold kernel; positivity

local notation "γ" => (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ))

lemma gaussian_mass {u τ : ℝ} (hu : 0 < u) (ht : 0 < τ) :
    Integrable (kernel u τ) γ ∧ (∫ z, kernel u τ z ∂γ) = 1/(u+τ) := by
  let b := (u+τ)/(4*u*τ)
  let f := fun x : ℝ => exp (-b * x^2)
  have hb : 0 < b := by unfold b; positivity
  have hi : Integrable f := integrable_exp_neg_mul_sq hb
  have eq : kernel u τ = fun z => (1/(4*π*u*τ)) * (f z.1 * f z.2) := by
    funext z
    unfold kernel f b
    rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]
    congr 1
    · field_simp
    · congr 1
      field_simp
      ring
  rw [eq]
  refine ⟨(hi.mul_prod hi).const_mul _, ?_⟩
  rw [integral_const_mul, integral_prod_mul f f]
  unfold f
  rw [integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]
  unfold b
  have hp := Real.pi_pos
  field_simp

/-- The remaining scalar contraction, after conditioning on the two
Gaussian sums, enters only through its bound in absolute value. -/
theorem gaussian_contraction {u τ : ℝ} (hu : 0 < u) (ht : 0 < τ)
    (m : ℝ) (q : ℝ × ℝ → ℝ) (hq : Measurable q) (hb : ∀ z, |q z| ≤ m^2) :
    (∫ z, kernel u τ z * q z ∂γ) ≤ m^2/(u+τ) := by
  have hi := (gaussian_mass hu ht).1.mul_const (m^2)
  have hdom (z : ℝ × ℝ) : ‖kernel u τ z * q z‖ ≤ kernel u τ z * m^2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (kernel_positive hu ht z)]
    exact mul_le_mul_of_nonneg_left (hb z) (kernel_positive hu ht z).le
  have hf := hi.mono' ((gaussian_mass hu ht).1.aestronglyMeasurable.mul
    hq.aestronglyMeasurable) (ae_of_all _ hdom)
  refine (integral_mono hf hi (fun z => ?_)).trans ?_
  · exact (le_abs_self _).trans (hdom z)
  · rw [integral_mul_const, (gaussian_mass hu ht).2]
    exact le_of_eq (by ring)

/-- Removing the planar Gaussian weight. No a priori integrability of k is needed. -/
theorem remove_weight {k w : α → ℝ} (hk : Measurable k) (hp : ∀ a, 0 ≤ k a)
    (hw : ∀ a, 0 ≤ w a) (B : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → Integrable (fun a => exp (-τ * w a) * k a) μ ∧
      (∫ a, exp (-τ * w a) * k a ∂μ) ≤ B) :
    Integrable k μ ∧ (∫ a, k a ∂μ) ≤ B := by
  let t := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have ht : ∀ n, 0 < t n := by intro n; unfold t; positivity
  let f := fun n a => exp (-t n * w a) * k a
  have hi : ∀ n, Integrable (f n) μ := fun n => (h _ (ht n)).1
  have hm : ∀ a, Monotone (fun n => ENNReal.ofReal (f n a)) := by
    intro a n m hnm
    have he : t m ≤ t n := by
      unfold t
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg he) (hw a))) (hp a))
  have hl : ∀ a, Tendsto (fun n => ENNReal.ofReal (f n a)) atTop (𝓝 (ENNReal.ofReal (k a))) := by
    intro a
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have he := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [f, t] using ((he.neg.mul_const (w a)).rexp.mul_const (k a))
  have hc := lintegral_tendsto_of_tendsto_of_monotone
    (f := fun n a => ENNReal.ofReal (f n a)) (F := fun a => ENNReal.ofReal (k a))
    (fun n => (hi n).aemeasurable.ennreal_ofReal) (ae_of_all μ hm) (ae_of_all μ hl)
  have hb : (∫⁻ a, ENNReal.ofReal (k a) ∂μ) ≤ ENNReal.ofReal B := by
    apply le_of_tendsto' hc
    intro n
    have hnn : 0 ≤ᵐ[μ] f n := ae_of_all _ (fun a => mul_nonneg (exp_pos _).le (hp a))
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) hnn]
    exact ENNReal.ofReal_le_ofReal (h _ (ht n)).2
  have hn : 0 ≤ᵐ[μ] k := ae_of_all _ hp
  have hint : Integrable k μ := ⟨hk.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hn] at hb
  have hb0 : 0 ≤ B := (integral_nonneg (μ := μ)
    (fun a => mul_nonneg (exp_pos _).le (hp a))).trans (h 1 one_pos).2
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff hb0).mp hb⟩


/-- Scalar input to the first estimate of Lemma 3.2. Here w(a) = |a|² and
P n a is the real diagonal entry of the n-th ordered product. The last field
is the finite Gaussian Fourier representation, expressed by conditioning
the contracted product on the two Gaussian sums. Their joint density and
the planar Fourier integral have been combined in kernel. -/
structure ProductData (μ : Measure α) (w k : α → ℝ) (u m : ℝ) where
  P : ℕ → α → ℝ
  measurable : ∀ n, Measurable (P n)
  contracted : ∀ n a, |P n a| ≤ m^2
  product_limit : ∀ a, Tendsto (fun n => P n a) atTop (𝓝 (k a))
  fourier : ∀ τ : ℝ, 0 < τ → ∀ n, ∃ q : ℝ × ℝ → ℝ, Measurable q ∧
    (∀ z, |q z| ≤ m^2) ∧ (∫ a, exp (-τ * w a) * P n a ∂μ) =
      ∫ z, kernel u τ z * q z ∂γ

theorem heat_estimate {w k : α → ℝ} {u m : ℝ} (hu : 0 < u)
    (hw : ∀ a, 0 ≤ w a) (hg : ∀ τ, 0 < τ → Integrable (fun a => exp (-τ * w a)) μ)
    (hk : Measurable k) (hp : ∀ a, 0 ≤ k a)
    (data : ProductData μ w k u m) :
    Integrable k μ ∧ (∫ a, k a ∂μ) ≤ m^2/u := by
  apply remove_weight hk hp hw
  intro τ ht
  let W := fun a => exp (-τ * w a)
  have hi : Integrable W μ := hg _ ht
  have hpos (a : α) : 0 < W a := exp_pos _
  have dom (a : α) : |k a| ≤ m^2 :=
    le_of_tendsto' (data.product_limit a).abs (fun n => data.contracted n a)
  constructor
  · refine (hi.mul_const (m^2)).mono' (hi.aestronglyMeasurable.mul hk.aestronglyMeasurable) ?_
    refine ae_of_all μ ?_
    intro a
    change ‖W a * k a‖ ≤ W a * m^2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos _)]
    exact mul_le_mul_of_nonneg_left (dom a) (hpos a).le
  · have lim : Tendsto (fun n => ∫ a, W a * data.P n a ∂μ) atTop
        (𝓝 (∫ a, W a * k a ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun a => W a * m^2)
        (fun n => hi.aestronglyMeasurable.mul (data.measurable n).aestronglyMeasurable)
        (hi.mul_const _)
      · intro n
        refine ae_of_all μ ?_
        intro a
        change ‖W a * data.P n a‖ ≤ W a * m^2
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos _)]
        exact mul_le_mul_of_nonneg_left (data.contracted n a) (hpos a).le
      · exact ae_of_all μ (fun a => (data.product_limit a).const_mul _)
    apply le_of_tendsto' lim
    intro n
    obtain ⟨q, hq, hb, eq⟩ := data.fourier τ ht n
    exact eq.le.trans ((gaussian_contraction hu ht m q hq hb).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hu (le_add_of_nonneg_right ht.le)))

/-- Both estimates composed, with no heat-kernel norm bound among the
hypotheses. The spectral Laplace representation is a pointwise identity,
not a bound on an integral over centres. -/
theorem square_bound_of_product [SFinite μ] (A : α → Op) {t : ℝ} (ht : 0 < t)
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hg : ∀ τ, 0 < τ → Integrable (fun a => exp (-τ * w a)) μ)
    (k : H → ℝ → α → ℝ) (hk : ∀ g, Measurable (Function.uncurry (k g)))
    (hn : ∀ g u, 0 < u → ∀ a, 0 ≤ k g u a)
    (data : ∀ g u, 0 < u → ProductData μ w (k g u) u ‖g‖)
    (hm : ∀ g, AEStronglyMeasurable (fun a => resolvent (A a) ht g) μ)
    (hspectral : ∀ g a, ‖resolvent (A a) ht g‖^2 =
      ∫ u : ℝ in Ioi 0, laplace t (k g) (u,a)) : Average.SquareBound μ A ht := by
  refine square_bound A ht k hk hn ?_ hm hspectral
  intro g u hu
  exact heat_estimate hu hw hg ((hk g).comp (measurable_const.prodMk measurable_id))
    (hn g u hu) (data g u hu)


/-- The planar Fourier transform with the 1/π normalization of the paper. -/
theorem planar_fourier {τ : ℝ} (ht : 0 < τ) (z : ℂ) :
    (1 / (π : ℂ)) * (∫ a : ℂ,
      Complex.exp (-(τ : ℂ) * ‖a‖^2 + (-Complex.I) * ⟪z,a⟫_ℝ)) =
      ((1/τ * exp (-(‖z‖^2)/(4*τ)) : ℝ) : ℂ) := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have htc : (τ : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0 < (τ : ℂ).re from ht), Complex.finrank_real_complex]
  push_cast
  rw [div_self (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, neg_sq, Complex.I_sq,
    neg_one_mul]
  field_simp

theorem planar_gaussian_integrable {τ : ℝ} (ht : 0 < τ) :
    Integrable (fun a : ℂ => exp (-τ * ‖a‖^2)) := by
  by_contra hn
  have e := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) ht
  rw [integral_undef hn] at e
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos ht) _).ne e

/-- Scalar spectral Laplace representation at a nonnegative spectral value. -/
theorem spectral_value {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    (∫ u : ℝ in Ioi 0, u * exp (-(t^2)*u) * exp (-x*u)) = 1/(x+t^2)^2 := by
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2)
    (show 0 < x+t^2 by positivity)
  have h2 : Real.Gamma 2 = 1 := by simp
  rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_two, h2, mul_one, div_pow, one_pow] at e
  rw [← e]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [Real.rpow_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring


/-- Laplace transform for any finite positive spectral measure on [0,∞).
We derive joint integrability rather than exchanging two formal integrals. -/
theorem spectral_laplace {t : ℝ} (ht : 0 < t) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
    (∫ x, 1/(x+t^2)^2 ∂ρ) =
      ∫ u : ℝ in Ioi 0, u * exp (-(t^2)*u) * (∫ x, exp (-x*u) ∂ρ) := by
  let f := fun x u : ℝ => u * exp (-(t^2)*u) * exp (-x*u)
  have hf : AEStronglyMeasurable (Function.uncurry f) (ρ.prod ν) := by
    apply Continuous.aestronglyMeasurable
    unfold Function.uncurry f
    fun_prop
  have hi : Integrable (Function.uncurry f) (ρ.prod ν) := by
    apply (integrable_prod_iff hf).mpr
    constructor
    · filter_upwards [hρ] with x hx
      change Integrable (f x) ν
      by_contra hn
      have he : (∫ u, f x u ∂ν) = 1/(x+t^2)^2 := spectral_value ht hx
      rw [integral_undef hn] at he
      exact (show 0 < 1/(x+t^2)^2 by positivity).ne he
    · refine (integrable_const (1/(t^2)^2 : ℝ)).mono' hf.norm.integral_prod_right' ?_
      filter_upwards [hρ] with x hx
      have heq : (∫ u, ‖f x u‖ ∂ν) = ∫ u, f x u ∂ν := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact Real.norm_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt hu) (exp_pos _).le)
          (exp_pos _).le)
      change ‖∫ u, ‖f x u‖ ∂ν‖ ≤ _
      have he : (∫ u, f x u ∂ν) = 1/(x+t^2)^2 := spectral_value ht hx
      rw [heq, he, Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (sq_nonneg t) (le_add_of_nonneg_left hx) 2)
  calc
    _ = ∫ x, (∫ u, f x u ∂ν) ∂ρ := integral_congr_ae
      (hρ.mono (fun _ hx => (spectral_value ht hx).symm))
    _ = ∫ u, (∫ x, f x u ∂ρ) ∂ν := integral_integral_swap hi
    _ = _ := by simp only [f, integral_const_mul]

/-- Combined estimate with only the spectral-measure evaluations of the
heat and resolvent forms, not the operator-valued Laplace transform. -/
theorem square_bound_of_spectral_data [SFinite μ] (A : α → Op) {t : ℝ} (ht : 0 < t)
    {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hg : ∀ τ, 0 < τ → Integrable (fun a => exp (-τ * w a)) μ)
    (k : H → ℝ → α → ℝ) (hk : ∀ g, Measurable (Function.uncurry (k g)))
    (data : ∀ g u, 0 < u → ProductData μ w (k g u) u ‖g‖)
    (hm : ∀ g, AEStronglyMeasurable (fun a => resolvent (A a) ht g) μ)
    (ρ : H → α → Measure ℝ) [∀ g a, IsFiniteMeasure (ρ g a)]
    (hsupp : ∀ g a, ∀ᵐ x ∂ρ g a, 0 ≤ x)
    (hheat : ∀ g a u, 0 < u → k g u a = ∫ x, exp (-x*u) ∂ρ g a)
    (hres : ∀ g a, ‖resolvent (A a) ht g‖^2 = ∫ x, 1/(x+t^2)^2 ∂ρ g a) :
    Average.SquareBound μ A ht := by
  refine square_bound_of_product A ht hw hg k hk ?_ data hm ?_
  · intro g u hu a
    rw [hheat g a u hu]
    exact integral_nonneg fun x => (exp_pos _).le
  · intro g a
    rw [hres, spectral_laplace ht _ (hsupp g a)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [laplace, hheat g a u hu]


/-- The area convention dm = dA / π. -/
def area : Measure ℂ := ENNReal.ofReal (1/π) • (volume : Measure ℂ)

lemma area_weight {τ : ℝ} (ht : 0 < τ) :
    Integrable (fun a : ℂ => exp (-τ * ‖a‖^2)) area :=
  (planar_gaussian_integrable ht).smul_measure ENNReal.ofReal_ne_top

theorem restrict_square_bound (A : α → Op) {t : ℝ} (ht : 0 < t)
    (h : Average.SquareBound μ A ht) (B : Set α) :
    Average.SquareBound (μ.restrict B) A ht := by
  intro g
  obtain ⟨hi, hb⟩ := h g
  refine ⟨hi.mono_measure Measure.restrict_le_self, ?_⟩
  exact (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ fun _ => sq_nonneg _) ((memLp_two_iff_integrable_sq_norm
      hi.aestronglyMeasurable).mp hi)).trans hb

/-- Specialization to A_a = aI - T on the normalized plane, with the
restricted version used for every measurable disk or selected square. -/
theorem planar_bound (T : Op) {t : ℝ} (ht : 0 < t)
    (k : H → ℝ → ℂ → ℝ) (hk : ∀ g, Measurable (Function.uncurry (k g)))
    (data : ∀ g u, 0 < u → ProductData area (fun a => ‖a‖^2) (k g u) u ‖g‖)
    (ρ : H → ℂ → Measure ℝ) [∀ g a, IsFiniteMeasure (ρ g a)]
    (hsupp : ∀ g a, ∀ᵐ x ∂ρ g a, 0 ≤ x)
    (hheat : ∀ g a u, 0 < u → k g u a = ∫ x, exp (-x*u) ∂ρ g a)
    (hres : ∀ g a, ‖resolvent (Hyponormal.A T a) ht g‖^2 = ∫ x, 1/(x+t^2)^2 ∂ρ g a) :
    Average.SquareBound area (Hyponormal.A T) ht ∧
      ∀ B : Set ℂ, Average.SquareBound (area.restrict B) (Hyponormal.A T) ht := by
  have : SFinite area := by unfold area; infer_instance
  have hc : Continuous (Hyponormal.A T) := by
    unfold Hyponormal.A
    simp only [Algebra.algebraMap_eq_smul_one]
    exact (continuous_id.smul continuous_const).sub continuous_const
  have hm (g : H) : AEStronglyMeasurable (fun a => resolvent (Hyponormal.A T a) ht g) area :=
    (((continuous_resolvent ht).comp hc).clm_apply continuous_const).aestronglyMeasurable
  have bound := square_bound_of_spectral_data (Hyponormal.A T) ht (fun a => sq_nonneg ‖a‖)
    (fun _ h => area_weight h) k hk data hm ρ hsupp hheat hres
  exact ⟨bound, restrict_square_bound _ ht bound⟩

end Hyponormal.Gaussian
