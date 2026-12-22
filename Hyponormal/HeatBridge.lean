module

public import Hyponormal.HeatProduct
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! # From a Gaussian-weighted operator estimate to the heat estimate

The only input to the bridge is the norm bound on each explicit finite
product. We construct the scalar representation used by Gaussian.ProductData
with a constant multiplier and the known scalar Gaussian mass. -/
noncomputable section
open Filter Topology ContinuousLinearMap Set MeasureTheory
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.HeatBridge
open HeatProduct HeatSquare Gaussian
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable (T D : H →L[ℂ] H) (a : ℂ)

theorem re_selfadj : IsSelfAdjoint (rePart T) := by
  rw [isSelfAdjoint_iff,star_eq_adjoint,rePart,map_add,adjoint_adjoint,add_comm]

theorem im_selfadj : IsSelfAdjoint (imPart T) := by
  rw [isSelfAdjoint_iff,star_eq_adjoint,imPart,map_smulₛₗ,map_neg,Complex.conj_I,neg_neg,
    map_sub,adjoint_adjoint,← neg_sub,smul_neg,neg_smul]

theorem re_shift : rePart (A T a) =
    rePart (-T) - ((-2*a.re : ℝ):ℂ) • (1:Op) := by
  have h : ((-2*a.re : ℝ) : ℂ) = -(a + conj a) := by
    rw [Complex.add_conj,neg_mul,Complex.ofReal_neg]
  rw [rePart,rePart,A,Algebra.algebraMap_eq_smul_one,map_sub,map_smulₛₗ,
    show adjoint (1:Op) = 1 from adjoint_id,map_neg,h,neg_smul,add_smul]
  abel

theorem im_shift : imPart (A T a) =
    imPart (-T) - ((-2*a.im : ℝ):ℂ) • (1:Op) := by
  have h : ((-2*a.im : ℝ) : ℂ) = Complex.I * (a - conj a) := by
    apply Complex.ext <;> simp
    ring
  rw [imPart,imPart,A,Algebra.algebraMap_eq_smul_one,map_sub,map_smulₛₗ,
    show adjoint (1:Op) = 1 from adjoint_id,map_neg,h,mul_smul,sub_smul]
  simp only [neg_smul,smul_sub,smul_neg]
  abel

def Weighted (T D : Op) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ τ : ℝ, 0 < τ → ∀ n : ℕ,
    ‖∫ a : ℂ, Real.exp (-τ * ‖a‖^2) •
      (step (A T a) D u ((n:ℝ)+1)⁻¹ ^ (n+1)) ∂area‖ ≤ 1/(u+τ)

variable (g : H) (u : ℝ) (n : ℕ)

lemma continuous_step :
    Continuous (fun a => step (A T a) D u ((n:ℝ)+1)⁻¹ ^ (n+1)) := by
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
  exact (hs _).pow (n+1)

lemma integrable_step (hu : 0 < u) {τ : ℝ} (ht : 0 < τ) :
    Integrable (fun a : ℂ => Real.exp (-τ * ‖a‖^2) •
      (step (A T a) D u ((n:ℝ)+1)⁻¹ ^ (n+1))) area := by
  refine (area_weight ht).mono'
    ((area_weight ht).aestronglyMeasurable.smul
      (continuous_step T D u n).aestronglyMeasurable) ?_
  apply ae_of_all
  intro z
  change ‖Real.exp (-τ * ‖z‖^2) • (step (A T z) D u ((n:ℝ)+1)⁻¹ ^ (n+1))‖ ≤ Real.exp (-τ * ‖z‖^2)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply mul_le_of_le_one_right (Real.exp_pos _).le
  exact power_bound (step_bound _ _ _ hu.le (by positivity)) _

omit [CompleteSpace H] in
def diag (g : H) : Op →L[ℝ] ℝ :=
  (innerSL ℝ g).comp ((ContinuousLinearMap.apply ℂ H g).restrictScalars ℝ)

omit [CompleteSpace H] in
lemma diag_apply (M : Op) : diag g M = ⟪M g,g⟫_ℝ := real_inner_comm (M g) g

omit [CompleteSpace H] in
lemma diag_bound (M : Op) : |diag g M| ≤ ‖M‖ * ‖g‖^2 := by
  rw [diag_apply,← Real.norm_eq_abs,sq,← mul_assoc]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (M.le_opNorm _) (norm_nonneg _))

theorem scalar_bound (hw : Weighted T D) (hu : 0 < u) {τ : ℝ} (ht : 0 < τ) :
    |∫ z, Real.exp (-τ * ‖z‖^2) * approx T D g u n z ∂area| ≤ ‖g‖^2/(u+τ) := by
  have e := (diag g).integral_comp_comm (integrable_step T D u n hu ht)
  simp only [map_smul,smul_eq_mul,diag_apply] at e
  unfold approx
  rw [e,← diag_apply]
  exact (diag_bound g _).trans ((mul_le_mul_of_nonneg_right (hw u hu τ ht n)
    (sq_nonneg ‖g‖)).trans (by rw [one_div,inv_mul_eq_div]))

theorem fourier (hw : Weighted T D) : Fourier T D := by
  intro x v hv τ ht m
  let I := ∫ z, Real.exp (-τ*‖z‖^2) * approx T D x v m z ∂area
  have hp : 0 < v + τ := add_pos hv ht
  have hI : |I| ≤ ‖x‖^2/(v+τ) := scalar_bound T D x v m hw hv ht
  refine ⟨fun _ => I * (v+τ), measurable_const, ?_, ?_⟩
  · intro z
    rw [abs_mul,abs_of_pos hp]
    exact (le_div_iff₀ hp).mp hI
  · rw [integral_mul_const,(gaussian_mass hv ht).2]
    change I = _
    field_simp

theorem heat (hc : commutator T = D * D†) (hw : Weighted T D) :
    HeatBound T := (bounds T D hc (fourier T D hw)).1

theorem square (hc : commutator T = D * D†) (hw : Weighted T D)
    {s : ℝ} (hs : 0 < s) : Average.SquareBound area (A T) hs ∧
      ∀ E : Set ℂ, Average.SquareBound (area.restrict E) (A T) hs :=
  planar T hs (heat T D hc hw)

end Hyponormal.HeatBridge
