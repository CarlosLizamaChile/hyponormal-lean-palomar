module

public import Hyponormal.AcrossPlane
public import Hyponormal.Superharmonic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section


/-!
# The distributional inequality across the plane

Integrate the four coordinate derivatives of the compactly supported
field χ (φ ∇U − U ∇φ). Its divergence has a one-sided bound off the
plane because the ordinary Laplacian and the radial derivative of U are
nonpositive. No derivatives across the plane are assumed.
-/

noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENat Topology ContDiff ComplexConjugate InnerProductSpace InnerProduct
namespace Hyponormal.AcrossPlane
open Determinant.Reflection
local notation "X" => (ℂ × ℂ)

section Operator
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : H →L[ℂ] H) (D : K →L[ℂ] H) (e : K)

lemma U_near {x : X} (hx : x.2 ≠ 0) (he : ‖e‖ = 1) :
    U T (D e) =ᶠ[𝓝 x] Superharmonic.U T D e := by
  filter_upwards [(continuous_snd.norm.tendsto x).eventually
    (lt_mem_nhds (norm_pos_iff.mpr hx))] with y hy
  rw [U,dite_eq_left hy]
  exact (Superharmonic.U_eq T D y.1 y.2 e (norm_pos_iff.mp hy) he).symm

lemma U_C2 {x : X} (hx : x.2 ≠ 0) (he : ‖e‖ = 1) :
    ContDiffAt ℝ 2 (U T (D e)) x :=
  ((Superharmonic.U_smooth T D x.1 x.2 e hx he).of_le (m := 2) (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).congr_of_eventuallyEq
    (U_near T D e hx he)

lemma U_lap_nonpos (hc : commutator T = D.comp (D†)) {x : X}
    (hx : x.2 ≠ 0) (he : ‖e‖ = 1) : lap (U T (D e)) x ≤ 0 := by
  have hs := U_C2 T D e hx he
  obtain ⟨L,hL,h⟩ := Superharmonic.U_superharmonic T D x.1 x.2 e hc hx he
  have h₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (U T (D e)) y :=
    (hs.eventually (by simp)).mono fun _ u => u.differentiableAt (by norm_num)
  have h₂ := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h₃ : PDE.LaplacianAt (U T (D e)) x (lap (U T (D e)) x) :=
    PDE.laplacian_of_fderiv h₁ h₂.hasFDerivAt
  have hz := U_near T D e hx he
  have hi : 0 ≤ L - lap (U T (D e)) x := by
    apply (h.sub h₃).nonneg
    filter_upwards [hz] with y hy
    rw [hz.self_of_nhds,hy,sub_self,sub_self]
  linarith

lemma U_radial_nonpos {x : X} (hx : x.2 ≠ 0) (he : ‖e‖ = 1) :
    radialTest (U T (D e)) x ≤ 0 := by
  let v := radialUnit x
  have hp := norm_pos_iff.mpr hx
  have h₀ : x = PDE.line x v 0 := by simp [PDE.line]
  have hd := (U_C2 T D e hx he).differentiableAt (by norm_num)
  have hd' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (PDE.line_deriv x v 0) h₀
  apply le_of_tendsto hd'.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [smul_eq_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
  simp only [Function.comp_apply,zero_add,← h₀]
  apply sub_nonpos.mpr
  have hle : ‖x.2‖ ≤ ‖(PDE.line x v t).2‖ := by
    change ‖x.2‖ ≤ ‖x.2 + t • (‖x.2‖⁻¹ • x.2)‖
    have hv : x.2 + t • (‖x.2‖⁻¹ • x.2) = (1+t*‖x.2‖⁻¹) • x.2 := by
      rw [add_smul,one_smul,smul_smul]
    rw [hv,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left hp.le (le_add_of_nonneg_right (by positivity))
  rw [U,dite_eq_left (hp.trans_le hle),U,dite_eq_left hp]
  have heq : (PDE.line x v t).1 = x.1 := by
    change x.1 + t • (0:ℂ) = x.1
    simp
  rw [heq]
  exact Oscillation.U_antitone T (D e) x.1 hp _ hle
end Operator

section Flux
variable {u φ : X → ℝ} {δ : ℝ}

def cutoff (δ : ℝ) (x : X) := χ δ ‖x.2‖

lemma cutoff_smooth (δ : ℝ) {x : X} (hx : x.2 ≠ 0) :
    ContDiffAt ℝ 1 (cutoff δ) x := by
  have hc : ContDiffAt ℝ 1 (fun y : X => ‖y.2‖) x :=
    contDiff_snd.contDiffAt.norm ℂ hx
  exact (Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp x
    ((hc.div_const δ).sub contDiffAt_const)

def flux (u φ : X → ℝ) (δ : ℝ) (v x : X) :=
  cutoff δ x * (φ x * fderiv ℝ u x v - u x * fderiv ℝ φ x v)

lemma flux_C1 (hδ : 0 < δ) (hs : ∀ x : X, x.2 ≠ 0 → ContDiffAt ℝ 2 u x)
    (hφ : ContDiff ℝ 2 φ) (v : X) : ContDiff ℝ 1 (flux u φ δ v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x.2 = 0
  · have h0 : ‖x.2‖ < δ := by simpa [hx]
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.norm.tendsto x).eventually (gt_mem_nhds h0)] with y hy
    have hz : ‖y.2‖ / δ ≤ 1 := (div_le_one hδ).mpr (le_of_lt hy)
    rw [flux,cutoff,χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz),zero_mul]
  · have h := hs x hx
    have h' := hφ.contDiffAt (x := x)
    exact (cutoff_smooth δ hx).mul
      (((h'.of_le (by norm_num)).mul ((h.fderiv_right (by norm_num)).clm_apply contDiffAt_const)).sub
      ((h.of_le (by norm_num)).mul ((h'.fderiv_right (by norm_num)).clm_apply contDiffAt_const)))

lemma flux_compact (hc : HasCompactSupport φ) (δ : ℝ) (v : X) :
    HasCompactSupport (flux u φ δ v) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (hc.isCompact.union (hc.fderiv ℝ).isCompact)
  apply Function.support_subset_iff'.mpr
  intro x hx
  rw [mem_union,not_or] at hx
  simp [flux,image_eq_zero_of_notMem_tsupport hx.1,image_eq_zero_of_notMem_tsupport hx.2]

set_option maxHeartbeats 600000 in
lemma deriv_zero {g : X → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : X) :
    Integrable (fun x => fderiv ℝ g x v) ∧ (∫ x, fderiv ℝ g x v) = 0 := by
  have h1 : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have h2 : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    (hc.fderiv ℝ).mono (by
      intro x hx hzero
      exact hx (by change fderiv ℝ g x v = 0; rw [hzero]; rfl))
  have hi := h1.integrable_of_hasCompactSupport (μ := volume) h2
  have hi' := hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  refine ⟨hi,?_⟩
  let : (volume : Measure X).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : X => (1:ℝ)) (g := g) (v := v)
    (by simp) (by simpa using hi) (by simpa using hi')
    (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable (by norm_num) x)
  simpa using h

lemma cutoff_deriv {x : X} (hx : x.2 ≠ 0) (δ : ℝ) (v : X) :
    fderiv ℝ (cutoff δ) x v =
      χ' δ ‖x.2‖ * ((v.2 * conj x.2).re / ‖x.2‖) := by
  have h₀ : x = PDE.line x v 0 := by simp [PDE.line]
  have hd := (cutoff_smooth δ hx).differentiableAt (by norm_num)
  have hd' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (PDE.line_deriv x v 0) h₀
  have hw : HasDerivAt (fun t : ℝ => (PDE.line x v t).2) v.2 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const v.2).const_add x.2
    rw [one_smul] at h
    exact h
  have hn := hw.norm_sq.sqrt (by rw [← h₀]; exact (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne')
  simp only [Real.sqrt_sq (norm_nonneg _),← h₀] at hn
  have hm := (χ_deriv δ ‖x.2‖).comp_of_eq 0 hn (by rw [← h₀])
  have hi : ⟪x.2,v.2⟫_ℝ = (v.2 * conj x.2).re := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply]
    rfl
  rw [hi, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at hm
  exact hd'.unique hm

lemma flux_deriv {x : X} (hx : x.2 ≠ 0) (δ : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiff ℝ 2 φ) (v : X) :
    fderiv ℝ (flux u φ δ v) x v =
      cutoff δ x * (φ x * fderiv ℝ (fderiv ℝ u) x v v -
        u x * fderiv ℝ (fderiv ℝ φ) x v v) +
      χ' δ ‖x.2‖ * ((v.2 * conj x.2).re / ‖x.2‖) *
        (φ x * fderiv ℝ u x v - u x * fderiv ℝ φ x v) := by
  have hu₁ := hu.differentiableAt (by norm_num)
  have hu₂ := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hφ₁ := hφ.differentiable (by norm_num) x
  have hφ₂ := (hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hv : DifferentiableAt ℝ (fun _ : X => v) x := differentiableAt_const _
  have h₁ := hφ₁.mul (hu₂.clm_apply hv)
  have h₂ := hu₁.mul (hφ₂.clm_apply hv)
  unfold flux
  erw [fderiv_mul ((cutoff_smooth δ hx).differentiableAt (by norm_num)) (h₁.sub h₂),
    fderiv_sub h₁ h₂, fderiv_mul hφ₁ (hu₂.clm_apply hv),
    fderiv_mul hu₁ (hφ₂.clm_apply hv), fderiv_clm_apply hu₂ hv,fderiv_clm_apply hφ₂ hv]
  simp only [Pi.mul_apply, Pi.sub_apply, add_apply,sub_apply,
    smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,smul_eq_mul,fderiv_const_apply,
    zero_apply,map_zero,zero_add,cutoff_deriv hx]
  ring

lemma radial_sum (x : X) (g : X → ℝ) :
    radialTest g x =
      x.2.re / ‖x.2‖ * fderiv ℝ g x PDE.C + x.2.im / ‖x.2‖ * fderiv ℝ g x PDE.D := by
  have he : radialUnit x =
      (x.2.re/‖x.2‖) • PDE.C + (x.2.im/‖x.2‖) • PDE.D := by
    ext <;> simp [PDE.C,PDE.D,radialUnit,Complex.real_smul,div_eq_mul_inv]
    calc
      _ = (↑‖x.2‖:ℂ)⁻¹ * (↑x.2.re + ↑x.2.im * Complex.I) := by rw [Complex.re_add_im]
      _ = _ := by ring
  rw [radialTest,he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

def divergence (u φ : X → ℝ) (δ : ℝ) (x : X) :=
  let d := fun v => fderiv ℝ (flux u φ δ v) x v
  d PDE.A + d PDE.B + d PDE.C + d PDE.D

lemma sum4 {a b c d : X → ℝ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) :
    (∫ x, (a+b+c+d) x) = (∫ x, a x) + (∫ x, b x) + (∫ x, c x) + (∫ x, d x) := by
  rw [integral_add' ((ha.add hb).add hc) hd, integral_add' (ha.add hb) hc,integral_add' ha hb]

theorem divergence_integral (hδ : 0 < δ) (hs : ∀ x : X, x.2 ≠ 0 → ContDiffAt ℝ 2 u x)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    Integrable (divergence u φ δ) ∧ (∫ x, divergence u φ δ x) = 0 := by
  have h (v : X) := deriv_zero (flux_C1 hδ hs hφ v) (flux_compact hc δ v) v
  obtain ⟨ha,ia⟩ := h PDE.A
  obtain ⟨hb,ib⟩ := h PDE.B
  obtain ⟨hc',ic⟩ := h PDE.C
  obtain ⟨hd,id'⟩ := h PDE.D
  refine ⟨((ha.add hb).add hc').add hd,?_⟩
  exact (sum4 ha hb hc' hd).trans (by rw [ia,ib,ic,id']; norm_num)

set_option maxHeartbeats 600000 in
theorem divergence_formula {x : X} (hx : x.2 ≠ 0) (δ : ℝ)
    (hu : ContDiffAt ℝ 2 u x) (hφ : ContDiff ℝ 2 φ) :
    divergence u φ δ x =
      cutoff δ x * (φ x * lap u x - u x * lap φ x) +
      χ' δ ‖x.2‖ * (φ x * radialTest u x - u x * radialTest φ x) := by
  have ha : (PDE.A.2 * conj x.2).re = 0 := by simp [PDE.A]
  have hb : (PDE.B.2 * conj x.2).re = 0 := by simp [PDE.B]
  have hc : (PDE.C.2 * conj x.2).re = x.2.re := by simp [PDE.C]
  have hd : (PDE.D.2 * conj x.2).re = x.2.im := by simp [PDE.D,Complex.mul_re]
  simp only [divergence, flux_deriv hx δ hu hφ, ha,hb,hc,hd,radial_sum,lap]
  ring

end Flux

section Extension

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : H →L[ℂ] H) (D : K →L[ℂ] H) (e : K)

/-- A pointwise comparison for the divergence away from w=0. -/
theorem cutoff_comparison (hc : commutator T = D.comp (D†)) (he : ‖e‖ = 1)
    {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) (hn : ∀ x, 0 ≤ φ x)
    {δ : ℝ} (hδ : 0 < δ) {x : X} (hx : x.2 ≠ 0) :
    χ δ ‖x.2‖ * (U T (D e) x * lap φ x) ≤
      -(error T (D e) φ δ x) - divergence (U T (D e)) φ δ x := by
  have h₁ : χ δ ‖x.2‖ * (φ x * lap (U T (D e)) x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
    (Real.smoothTransition.nonneg _) (mul_nonpos_of_nonneg_of_nonpos (hn x)
      (U_lap_nonpos T D e hc hx he))
  have h₂ : χ' δ ‖x.2‖ * (φ x * radialTest (U T (D e)) x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (χ'_nonneg hδ _) (mul_nonpos_of_nonneg_of_nonpos (hn x)
      (U_radial_nonpos T D e hx he))
  rw [divergence_formula hx δ (U_C2 T D e hx he) hφ,error,cutoff]
  linarith only [h₁,h₂]

/-- Integration by parts is applied to actually constructed C¹ compactly
supported fields. A null set suffices for the pointwise inequality. -/
theorem cutoff_ibp (hc : commutator T = D.comp (D†)) (he : ‖e‖ = 1)
    {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) (hn : ∀ x, 0 ≤ φ x)
    (hs : HasCompactSupport φ) (δ : ℝ) (hδ : 0 < δ) :
    (∫ x : X, χ δ ‖x.2‖ * (U T (D e) x * lap φ x)) ≤ -∫ x : X, error T (D e) φ δ x := by
  obtain ⟨hi,h0⟩ := divergence_integral hδ (fun _ hx => U_C2 T D e hx he) hφ hs
  have hE := error_integrable T (D e) hφ hs hδ
  refine (integral_mono_ae (cut_integrable T (D e) hφ hs δ)
    (hE.neg.sub hi) ?_).trans_eq ?_
  · filter_upwards [ae_off] with x hx
    exact cutoff_comparison T D e hc he hφ hn hδ hx
  · rw [integral_sub' hE.neg hi,h0,sub_zero]
    simp only [Pi.neg_apply,integral_neg]

/-- For every nonnegative compactly supported C² test function on ℂ²,
the distribution −ΔU is nonnegative, including across the plane w=0. -/
theorem distribution_nonpositive (hc : commutator T = D.comp (D†)) (he : ‖e‖ = 1)
    {φ : X → ℝ} (hφ : ContDiff ℝ 2 φ) (hn : ∀ x, 0 ≤ φ x)
    (hs : HasCompactSupport φ) :
    (∫ x : X, U T (D e) x * lap φ x) ≤ 0 :=
  distribution_of_ibp T (D e) hφ hs (cutoff_ibp T D e hc he hφ hn hs)

end Extension
end Hyponormal.AcrossPlane
