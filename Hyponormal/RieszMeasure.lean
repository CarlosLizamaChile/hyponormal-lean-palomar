module

public import Hyponormal.IntegrationParts
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section


/-!
# The positive measure of the distribution −ΔU

The distribution on C² tests is extended to a positive linear functional
on all real continuous compactly supported functions by the M. Riesz
extension theorem. A smooth bump on the support of each continuous test
supplies the order bound used by the extension. Riesz–Markov–Kakutani
then gives the locally finite positive Borel measure.
-/

noncomputable section
open MeasureTheory Set Metric Filter CompactlySupported
open scoped Topology ENNReal ContDiff InnerProduct
namespace Hyponormal.AcrossPlane
local notation "X" => (ℂ × ℂ)
local notation "E" => C_c(ℂ × ℂ, ℝ)

lemma lap_add {f g : X → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : X) :
    lap (fun y => f y + g y) x = lap f x + lap g x := by
  have h₁ : fderiv ℝ (fun y => f y + g y) = fun y => fderiv ℝ f y + fderiv ℝ g y :=
    funext fun y => fderiv_fun_add (hf.differentiable (by norm_num) y)
      (hg.differentiable (by norm_num) y)
  have h₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h₃ := (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  simp only [lap,h₁,fderiv_fun_add h₂ h₃,_root_.add_apply]
  ring

lemma lap_smul {f : X → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : X) :
    lap (fun y => c • f y) x = c * lap f x := by
  have h₁ : fderiv ℝ (fun y => c • f y) = fun y => c • fderiv ℝ f y :=
    funext fun y => fderiv_fun_const_smul (hf.differentiable (by norm_num) y) c
  have h₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  simp only [lap,h₁,fderiv_fun_const_smul h₂ c,_root_.smul_apply]
  simp only [smul_eq_mul]
  ring

def tests : Submodule ℝ E where
  carrier := {f : E | ContDiff ℝ 2 (f : X → ℝ)}
  zero_mem' := by
    change ContDiff ℝ 2 (fun _ : X => (0:ℝ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ 2 (f : X → ℝ) at hf
    change ContDiff ℝ 2 (g : X → ℝ) at hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ 2 (f : X → ℝ) at hf
    exact hf.const_smul c

lemma test_smooth (f : tests) : ContDiff ℝ 2 (f.val : X → ℝ) := f.property

lemma tests_majorize (g : E) : ∃ f : tests, (f : E) + g ≥ 0 := by
  obtain ⟨C,hC⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous_toFun
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:X)).mp
    g.hasCompactSupport.isCompact.isBounded
  let b : ContDiffBump (0:X) := ⟨max 1 R, max 1 R + 1, by positivity, by linarith⟩
  let f : E := ⟨⟨b, b.continuous⟩,b.hasCompactSupport⟩
  have hf : ContDiff ℝ 2 (f : X → ℝ) := b.contDiff (n := 2)
  refine ⟨⟨C • f, hf.const_smul C⟩,?_⟩
  intro x
  change 0 ≤ C * b x + g x
  by_cases hx : x ∈ tsupport g
  · have h : x ∈ closedBall (0:X) b.rIn :=
      closedBall_subset_closedBall (le_max_right 1 R) (hR hx)
    rw [b.one_of_mem_closedBall h,mul_one]
    linarith only [neg_le_abs (g x),show |g x| ≤ C from hC x]
  · rw [image_eq_zero_of_notMem_tsupport hx,add_zero]
    exact mul_nonneg ((norm_nonneg _).trans (hC x)) b.nonneg

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : H →L[ℂ] H) (D : K →L[ℂ] H) (e : K)

lemma test_integrable (ξ : H) (f : tests) :
    Integrable (fun x => U T ξ x * lap f.val x) :=
  (U_locally_integrable T ξ).integrable_smul_right_of_hasCompactSupport
    (lap_continuous (test_smooth f)) (lap_compact f.val.hasCompactSupport)

def distribution (ξ : H) : tests →ₗ[ℝ] ℝ where
  toFun := fun f => -(∫ x, U T ξ x * lap f.val x)
  map_add' := by
    intro f g
    change -(∫ x, U T ξ x * lap (fun y => f.val y + g.val y) x) = _
    simp_rw [lap_add (test_smooth f) (test_smooth g),mul_add]
    rw [integral_add (test_integrable T ξ f) (test_integrable T ξ g)]
    ring
  map_smul' := by
    intro c f
    change -(∫ x, U T ξ x * lap (fun y => c • f.val y) x) =
      c * -(∫ x, U T ξ x * lap f.val x)
    simp_rw [lap_smul (test_smooth f) c,mul_left_comm (U T ξ _) c]
    rw [integral_const_mul]
    ring

theorem positive_extension (hc : commutator T = D.comp (D†)) (he : ‖e‖ = 1) :
    ∃ Λ : E →ₗ[ℝ] ℝ, (∀ f : tests, Λ f.val = distribution T (D e) f) ∧
      ∀ f, 0 ≤ f → 0 ≤ Λ f := by
  let p : E →ₗ.[ℝ] ℝ := ⟨tests, distribution T (D e)⟩
  let C : PointedCone ℝ E :=
    { carrier := {f : E | ∀ x, 0 ≤ f x}
      zero_mem' := fun _ => le_rfl
      add_mem' := fun {_ _} hf hg x => add_nonneg (hf x) (hg x)
      smul_mem' := fun c _ hf x => mul_nonneg c.val_nonneg (hf x) }
  have hp : ∀ f : p.domain, (f : E) ∈ C → 0 ≤ p f := by
    intro f hf
    change 0 ≤ -(∫ x, U T (D e) x * lap f.val x)
    exact neg_nonneg.mpr (distribution_nonpositive T D e hc he (test_smooth f)
      hf f.val.hasCompactSupport)
  exact riesz_extension C p hp tests_majorize

theorem riesz_measure (hc : commutator T = D.comp (D†)) (he : ‖e‖ = 1) :
    ∃ μ : Measure X, IsLocallyFiniteMeasure μ ∧
      ∀ φ : X → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = -(∫ x, U T (D e) x * lap φ x) := by
  obtain ⟨Λ,hΛ,hpos⟩ := positive_extension T D e hc he
  let L := PositiveLinearMap.mk₀ Λ hpos
  refine ⟨RealRMK.rieszMeasure L,?_,?_⟩
  · unfold RealRMK.rieszMeasure
    infer_instance
  intro φ hφ hs
  let f : E := ⟨⟨φ,hφ.continuous⟩,hs⟩
  exact (RealRMK.integral_rieszMeasure L f).trans (hΛ ⟨f,hφ⟩)

end Hyponormal.AcrossPlane
