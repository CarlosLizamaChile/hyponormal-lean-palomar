module

public import Hyponormal.Divergence
public import Hyponormal.Averages
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory Filter Set Metric ContinuousLinearMap Topology
noncomputable section
namespace Hyponormal.Tests
open Hyponormal Correction
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
local notation "Op" => (H →L[ℂ] H)

/-! Realization of the tests in the Banach space C(K) on any compact
parameter space. The measure is finite. -/
def integrateAgainst (v : C(α,H)) : C(α,ℂ) →L[ℂ] H :=
  let L : C(α,ℂ) →ₗ[ℂ] H :=
    { toFun := fun f => ∫ a, f a • v a ∂μ
      map_add' := by
        intro f g
        simp only [add_apply, add_smul]
        exact integral_add
          ((f.continuous.smul v.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((g.continuous.smul v.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
      map_smul' := by
        intro c f
        simp only [smul_apply,smul_assoc, RingHom.id_apply]
        exact integral_smul _ _ }
  L.mkContinuous (‖v‖ * μ.real univ) (by
    intro f
    have h : ∀ᵐ a ∂μ, ‖f a • v a‖ ≤ ‖f‖ * ‖v‖ :=
      ae_of_all _ (fun a => by
        rw [norm_smul]
        exact mul_le_mul (f.norm_coe_le_norm _) (v.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _))
    exact (norm_integral_le_of_norm_le_const h).trans_eq (by ring))

def mulCoord (z : C(α,ℂ)) : C(α,ℂ) →L[ℂ] C(α,ℂ) :=
  ContinuousLinearMap.mul ℂ _ z

def mass : C(α,ℂ) →L[ℂ] ℂ :=
  integrateAgainst μ (1 : C(α,ℂ))

lemma mass_eq (f : C(α,ℂ)) : mass μ f = ∫ a, f a ∂μ := by
  change (∫ a, f a • (1 : ℂ) ∂μ) = _
  simp

variable (T : H →L[ℂ] H) (x : H) (z : C(α,ℂ)) {r t : ℝ}
omit [CompactSpace α] [CompleteSpace H] [MeasurableSpace α] [OpensMeasurableSpace α] in
lemma contA : Continuous (fun a => Hyponormal.A T (z a)) := by
  simp only [Hyponormal.A, Algebra.algebraMap_eq_smul_one]
  exact (z.continuous.smul continuous_const).sub continuous_const

def sol (hr : 0 < r) : C(α,H) where
  toFun a := minimizer (Hyponormal.A T (z a)) hr x
  continuous_toFun := by
    change Continuous (fun a => Correction.resolvent (Hyponormal.A T (z a)) hr (adjoint (Hyponormal.A T (z a)) x))
    exact ((continuous_resolvent hr).comp (contA T z)).clm_apply
      ((adjoint.continuous.comp (contA T z)).clm_apply continuous_const)

def cost (hr : 0 < r) : ℝ :=
  Real.sqrt (∫ a, err (Hyponormal.A T (z a)) hr x ^ 2 ∂μ)

theorem intErr (hr : 0 < r) : Integrable (fun a => err (Hyponormal.A T (z a)) hr x ^ 2) μ := by
  have cu := (sol T x z hr).continuous
  simp_rw [err_sq,residual_apply]
  exact (((continuous_const.sub ((contA T z).clm_apply cu)).norm.pow 2).add
    ((continuous_const.mul cu.norm).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem step (hr : 0 < r) (ht : 0 < t) (hl : r/2 ≤ t) (hu : t ≤ r)
    (hG : Average.SquareBound μ (fun a => Hyponormal.A T (z a)) ht) (g : C(α,ℂ)) :
    ‖integrateAgainst μ (sol T x z ht) g - integrateAgainst μ (sol T x z hr) g‖ ≤
      3/2 * cost μ T x z hr * ‖g‖ := by
  let u := sol T x z hr
  have cu := u.continuous
  have hu2 : MemLp u 2 μ := cu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun a => g a • Correction.resolvent (Hyponormal.A T (z a)) ht (u a)) μ :=
    (g.continuous.smul (((continuous_resolvent ht).comp (contA T z)).clm_apply cu)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : r * Real.sqrt (∫ a, ‖u a‖^2 ∂μ) ≤ cost μ T x z hr := by
    conv_lhs => lhs; rw [← Real.sqrt_sq hr.le]
    rw [← Real.sqrt_mul (sq_nonneg _),← integral_const_mul]
    apply Real.sqrt_le_sqrt
    refine integral_mono (hu2.norm.integrable_sq.const_mul _) (intErr μ T x z hr) ?_
    intro a
    simp only [err_sq]
    rw [← mul_pow]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hh := Average.eq_3_4 _ hr ht hl hu hG (fun a => adjoint (Hyponormal.A T (z a)) x)
    hu2 (norm_nonneg g) (ae_of_all _ (fun a => g.norm_coe_le_norm a)) hi
  change ‖(∫ a, g a • sol T x z ht a ∂μ) - ∫ a, g a • u a ∂μ‖ ≤ _
  rw [← integral_sub (f := fun a => g a • sol T x z ht a) (g := fun a => g a • u a) (μ := μ)
    ((g.continuous.smul (sol T x z ht).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((g.continuous.smul cu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  simp_rw [← smul_sub]
  refine hh.trans ?_
  change 3/2 * r * ‖g‖ * Real.sqrt (∫ a, ‖u a‖^2 ∂μ) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg g)]
theorem weak_bound (hr : 0 < r) (g : C(α,ℂ)) :
    ‖(integrateAgainst μ (sol T x z hr) (mulCoord z g) -
      T (integrateAgainst μ (sol T x z hr) g)) - mass μ g • x‖ ≤
    Real.sqrt (∫ a, ‖g a‖^2 ∂μ) * cost μ T x z hr := by
  let u := sol T x z hr
  let v := fun a => residual (Hyponormal.A T (z a)) hr x
  have cv : Continuous v := continuous_const.sub ((contA T z).clm_apply u.continuous)
  have hv : MemLp v 2 μ := cv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : MemLp g 2 μ := g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : Integrable (fun a => g a • u a) μ :=
    (g.continuous.smul u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun a => (mulCoord z g) a • u a) μ :=
    ((mulCoord z g).continuous.smul u.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun a => T (g a • u a)) μ :=
    (T.continuous.comp (g.continuous.smul u.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hq : Integrable (fun a => g a • x) μ :=
    (g.continuous.smul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hl : Real.sqrt (∫ a, ‖v a‖^2 ∂μ) ≤ cost μ T x z hr := by
    apply Real.sqrt_le_sqrt
    apply integral_mono hv.norm.integrable_sq (intErr μ T x z hr)
    intro a
    dsimp only
    rw [err_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have eq (a : α) : (mulCoord z g) a • u a - T (g a • u a) - g a • x = - (g a • v a) := by
    change (z a * g a) • u a - T (g a • u a) - g a • x =
        - (g a • (x - Hyponormal.A T (z a) (u a)))
    rw [A_apply, mul_comm, mul_smul, map_smul, smul_sub, smul_sub]
    abel
  rw [mass_eq, ← integral_smul_const]
  change ‖((∫ a, (mulCoord z g) a • u a ∂μ) - T (∫ a, g a • u a ∂μ)) -
      ∫ a, g a • x ∂μ‖ ≤ _
  rw [← T.integral_comp_comm hi, ← integral_sub hj hk]
  have hsub : Integrable (fun a => (mulCoord z g) a • u a - T (g a • u a)) μ := hj.sub hk
  rw [← integral_sub hsub hq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [eq,norm_neg,norm_smul]
  have hh := Average.holder_norm hg.norm hv.norm
  simp only [norm_norm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _))

/-- A conditional form of Proposition 3.3. The two scalar Cauchy identities
on the compact support of the cutoff and (3.3) are explicit external inputs.
No assumption of convergence or boundedness of the limiting vector map is made. -/
theorem integral_divergence (ht : IsHyponormal T) (htr : Transitive T)
    (hx : x ≠ 0) (hr : 0 < r)
    (hG : ∀ n, Average.SquareBound μ (fun a => Hyponormal.A T (z a)) (radius_pos hr n))
    (f : C(α,ℂ)) {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ spectrum ℂ T) (hz₁ : z₁ ∈ spectrum ℂ T)
    (hn₀ : Hyponormal.A T z₀ ≠ 0) (hn₁ : Hyponormal.A T z₁ ≠ 0) {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hu₀ : ∀ w ∈ closedBall z₀ r₀, IsUnit (w • (1 : C(α,ℂ) →L[ℂ] C(α,ℂ)) - mulCoord z))
    (hu₁ : ∀ w ∈ closedBall z₁ r₁, IsUnit (w • (1 : C(α,ℂ) →L[ℂ] C(α,ℂ)) - mulCoord z))
    (hc₀ : ∀ w ∈ closedBall z₀ r₀, mass μ (cutKernel (mulCoord z) f w) = 0)
    (hc₁ : ∀ w ∈ closedBall z₁ r₁, mass μ (cutKernel (mulCoord z) f w) = -1) :
    ¬ Summable (fun n => cost μ T x z (radius_pos hr n)) := by
  intro hs
  let U := fun n => integrateAgainst μ (sol T x z (radius_pos hr n))
  refine divergence_from_tests ht htr hx (mulCoord z) (mass μ) f U
    (fun _ => Real.sqrt_nonneg _) ?_ ?_ hz₀ hz₁ hn₀ hn₁ hr₀ hr₁ hu₀ hu₁ hc₀ hc₁ hs
  · intro n g
    exact step μ T x z (radius_pos hr n) (radius_pos hr (n+1))
      (radius_next _ _).ge
      (by rw [radius_next]; linarith [radius_pos hr n]) (hG (n+1)) g
  · intro g
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => weak_bound μ T x z (radius_pos hr n) g) ?_
    simpa using hs.tendsto_atTop_zero.const_mul (Real.sqrt (∫ a, ‖g a‖^2 ∂μ))

end Hyponormal.Tests
