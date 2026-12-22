module

public import Hyponormal.HeatSquare
public import Hyponormal.Factor
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section


/-! # Bounded Lie–Trotter formula in Lemma 3.2

At a centre a, B = aI - T. The names rePart and imPart denote
twice the real and imaginary parts, accounting for the time factor 1/4.
No commutativity of different factors is used. The representation of
each finite product by a Gaussian integral is isolated below.
-/
noncomputable section
open Filter Topology ContinuousLinearMap Set MeasureTheory
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.HeatProduct
open HeatSquare
open Correction
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable (B T : H →L[ℂ] H) (g v : H) (u : ℝ) {t : ℝ}

omit [CompleteSpace H] in
lemma power_bound {P : Op} (hp : ‖P‖ ≤ 1) (n : ℕ) : ‖P^n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h,pow_zero,one_def]
    exact norm_id_le
  exact (norm_pow_le' _ h).trans (pow_le_one₀ (norm_nonneg _) hp)

omit [CompleteSpace H] in
lemma telescope {P Q : Op} (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (n : ℕ) :
    ‖P^n - Q^n‖ ≤ n * ‖P-Q‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ‖(P^n - Q^n)*P + Q^n*(P-Q)‖ := by
        rw [pow_succ,pow_succ,sub_mul,mul_sub]
        congr 1
        abel
      _ ≤ ‖P^n - Q^n‖ * ‖P‖ + ‖Q^n‖ * ‖P-Q‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ n * ‖P-Q‖ * 1 + 1 * ‖P-Q‖ :=
        add_le_add (mul_le_mul ih hp (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (power_bound hq n) (norm_nonneg _))
      _ = _ := by simp [add_mul]

omit [CompleteSpace H] in
theorem product_approx {P Q : ℝ → Op} {X : Op}
    (hp : HasDerivAt P X 0) (hq : HasDerivAt Q X 0) (h : P 0 = Q 0)
    (pc : ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ 1) (qc : ∀ t : ℝ, 0 ≤ t → ‖Q t‖ ≤ 1) :
    Tendsto (fun n : ℕ => ‖P (n:ℝ)⁻¹ ^ n - Q (n:ℝ)⁻¹ ^ n‖) atTop (𝓝 0) := by
  have hs := (hp.sub hq).tendsto_slope_zero_right
  simp only [Pi.sub_apply,zero_add,h,sub_self,sub_zero] at hs
  have hn := (hs.comp (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).norm
  simp only [Function.comp_def, norm_zero, inv_inv, norm_smul,Real.norm_eq_abs,
    Nat.abs_cast] at hn
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => telescope
    (pc _ (by positivity)) (qc _ (by positivity)) n) hn

lemma semigroup_bound (hu : 0 ≤ u) : ‖semigroup B u‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact contraction B x u hu

lemma zero_deriv :
    HasDerivAt (fun t : ℝ => semigroup B (t*u)) (u • (-(B† * B))) 0 := by
  have h := hasDerivAt_exp_smul_const' (u • (-(B† * B))) (0:ℝ)
  simpa only [zero_mul,zero_smul,NormedSpace.exp_zero,mul_one,smul_smul,semigroup] using h

def rePart (B : Op) := B + B†
def imPart (B : Op) := (-Complex.I) • (B - B†)

lemma parts :
    (rePart B)† * rePart B + (imPart B)† * imPart B =
      B† * B + B† * B + (B * B† + B * B†) := by
  rw [rePart,imPart,map_add,adjoint_adjoint,map_smulₛₗ,map_sub,adjoint_adjoint,
    map_neg,Complex.conj_I,neg_neg,smul_mul_assoc,mul_smul_comm,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul]
  noncomm_ring

variable (D : H →L[ℂ] H)

def step (B D : Op) (u t : ℝ) :=
  semigroup (rePart B) (t*(u/4)) * semigroup (imPart B) (t*(u/4)) *
    semigroup (D†) (t*(u/2))

lemma step_bound (hu : 0 ≤ u) {x : ℝ} (hx : 0 ≤ x) : ‖step B D u x‖ ≤ 1 := by
  have mul {X Y : Op} (h : ‖X‖ ≤ 1) (k : ‖Y‖ ≤ 1) : ‖X * Y‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul h k (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact mul (mul (semigroup_bound _ _ (by positivity)) (semigroup_bound _ _ (by positivity)))
    (semigroup_bound _ _ (by positivity))

lemma step_slope (hc : commutator B = D * D†) :
    HasDerivAt (step B D u) (u • (-(B† * B))) 0 := by
  have e := ((zero_deriv (rePart B) (u/4)).mul
    (zero_deriv (imPart B) (u/4))).mul (zero_deriv (D†) (u/2))
  have hs (M : Op) (z : ℝ) : semigroup M (0*z) = 1 := by
    rw [zero_mul,semigroup,zero_smul,NormedSpace.exp_zero]
  simp only [Pi.mul_apply, hs, mul_one, one_mul, adjoint_adjoint] at e
  convert e using 1
  · rfl
  rw [← hc,commutator,← smul_add, ← neg_add,parts]
  module

/-- Norm convergence of the three ordered contraction factors. -/
theorem trotter (hc : commutator B = D * D†) (hu : 0 < u) :
    Tendsto (fun n : ℕ => step B D u (n:ℝ)⁻¹ ^ n) atTop (𝓝 (semigroup B u)) := by
  have h₀ : step B D u 0 = semigroup B (0*u) := by
    simp only [step,semigroup,zero_mul,zero_smul,NormedSpace.exp_zero,mul_one]
  have e := product_approx (step_slope B u D hc) (zero_deriv B u) h₀
    (fun _ hx => step_bound B u D hu.le hx) (fun _ hx => semigroup_bound _ _ (mul_nonneg hx hu.le))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : semigroup B ((n:ℝ)⁻¹ * u) ^ n = semigroup B u := by
    let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
    rw [semigroup, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, ← mul_assoc, mul_inv_cancel₀ p, one_mul]
    rfl
  rw [hs]

def approx (T D : Op) (g : H) (u : ℝ) (n : ℕ) (a : ℂ) : ℝ :=
  ⟪(step (A T a) D u ((n:ℝ)+1)⁻¹ ^ (n+1)) g,g⟫_ℝ

lemma approx_bound (hu : 0 < u) (n : ℕ) (a : ℂ) :
    |approx T D g u n a| ≤ ‖g‖^2 := by
  let P := step (A T a) D u ((n:ℝ)+1)⁻¹ ^ (n+1)
  have hP : ‖P‖ ≤ 1 := power_bound (step_bound _ _ _ hu.le (by positivity)) _
  rw [approx, ← Real.norm_eq_abs, sq]
  apply (norm_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_right ((P.le_of_opNorm_le hP g).trans (one_mul _).le) (norm_nonneg _)

lemma approx_cont (n : ℕ) : Continuous (approx T D g u n) := by
  have hc := continuous_A T
  have ha : Continuous (fun a => (A T a)†) := adjoint.continuous.comp hc
  have hr : Continuous (fun a => rePart (A T a)) := hc.add ha
  have hi : Continuous (fun a => imPart (A T a)) :=
    (continuous_const (y := -Complex.I)).smul (hc.sub ha)
  let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
  have he (f : ℂ → Op) (hf : Continuous f) (r : ℝ) :
      Continuous (fun a => semigroup (f a) r) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const (y := r)).smul (((adjoint.continuous.comp hf).mul hf).neg))
  have hs (t : ℝ) : Continuous (fun a => step (A T a) D u t) :=
    ((he _ hr _).mul (he _ hi _)).mul continuous_const
  exact (((hs _).pow (n+1)).clm_apply continuous_const).inner continuous_const

lemma shifted (hc : commutator T = D * D†) (a : ℂ) :
    commutator (A T a) = D * D† := by
  have he : T† * T = T * T† + D * D† := by
    rw [commutator,sub_eq_iff_eq_add] at hc
    exact hc.trans (add_comm _ _)
  rw [commutator,A,Algebra.algebraMap_eq_smul_one,map_sub,map_smulₛₗ,
    show adjoint (1:Op) = 1 from adjoint_id]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,he,smul_sub]
  rw [smul_comm (conj a) a]
  abel

lemma approx_limit (hc : commutator T = D * D†) (hu : 0 < u) (a : ℂ) :
    Tendsto (fun n => approx T D g u n a) atTop (𝓝 (heat T g u a)) := by
  have h := (trotter (A T a) u D (shifted T D hc a) hu).comp (tendsto_add_atTop_nat 1)
  have hq : Continuous (fun P : Op => ⟪P g,g⟫_ℝ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have he := (hq.tendsto _).comp h
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,approx,heat,trajectory] using he

open Gaussian

/-- The weighted inequality for this ordered product is proved in
HeatBound.lean and is converted to this form by HeatBridge.lean. The index n uses n+1 factors, so there
is no zero-step convention, and no probability-space data are assumed. -/
def Fourier (T D : Op) : Prop :=
  ∀ (g : H) (u : ℝ), 0 < u → ∀ τ : ℝ, 0 < τ → ∀ n : ℕ,
    ∃ q : ℝ × ℝ → ℝ, Measurable q ∧ (∀ z, |q z| ≤ ‖g‖^2) ∧
      (∫ a, Real.exp (-τ * ‖a‖^2) * approx T D g u n a ∂area) =
        ∫ z, kernel u τ z * q z ∂((volume : Measure ℝ).prod volume)

def productData (hc : commutator T = D * D†) (hf : Fourier T D) (hu : 0 < u) :
    ProductData area (fun a : ℂ => ‖a‖^2) (heat T g u) u ‖g‖ where
  P := approx T D g u
  measurable n := (approx_cont T g u D n).measurable
  contracted := approx_bound T g u D hu
  product_limit := approx_limit T g u D hc hu
  fourier := hf g u hu

/-- Lemma 3.2 from the remaining finite-dimensional Gaussian identity,
with the actual endomorphism D and exponential products. -/
theorem bounds (hc : commutator T = D * D†) (hf : Fourier T D) :
    HeatBound T ∧ ∀ t : ℝ, ∀ ht : 0 < t, Average.SquareBound area (A T) ht ∧
      ∀ E : Set ℂ, Average.SquareBound (area.restrict E) (A T) ht := by
  have e := heat_of_product T (fun x r hr => productData T x r D hc hf hr)
  exact ⟨e, fun _ ht => planar T ht e⟩

theorem bounds_of_hyponormal (ht : IsHyponormal T)
    (hf : ∀ C : Op, commutator T = C * C† → Fourier T C) :
    HeatBound T ∧ ∀ t : ℝ, ∀ hr : 0 < t, Average.SquareBound area (A T) hr ∧
      ∀ E : Set ℂ, Average.SquareBound (area.restrict E) (A T) hr := by
  obtain ⟨C,hC,-⟩ := commutator_factor ht
  exact bounds T C hC (hf C hC)

end Hyponormal.HeatProduct
