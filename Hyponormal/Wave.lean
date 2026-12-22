module

public import Hyponormal.HeatSquare

@[expose] public section


/-! # The elementary cosine factors in the planar Gaussian argument. -/
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Hyponormal.Wave

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def wave (B : H →L[ℂ] H) (t : ℝ) :=
  ((2 : ℂ)⁻¹) • (NormedSpace.exp (((t:ℂ)*Complex.I) • B) +
    NormedSpace.exp ((-((t:ℂ)*Complex.I)) • B))


/-- The exponential of itB is unitary on any complex Hilbert space. -/
theorem unitary_exp {B : H →L[ℂ] H} (hb : adjoint B = B) (t : ℝ) :
    NormedSpace.exp (((t:ℂ)*Complex.I) • B) ∈ unitary (H →L[ℂ] H) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℝ (H →L[ℂ] H)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff,star_smul,star_eq_adjoint,hb,Complex.star_def,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,neg_smul]

/-- No nontriviality assumption on the Hilbert space is needed. -/
theorem norm_exp_le {B : H →L[ℂ] H} (hb : adjoint B = B) (t : ℝ) :
    ‖NormedSpace.exp (((t:ℂ)*Complex.I) • B)‖ ≤ 1 := by
  have hu := (Unitary.mem_iff.mp (unitary_exp hb t)).1
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq,← CStarRing.norm_star_mul_self,hu,one_pow]
  exact ContinuousLinearMap.norm_id_le

omit [CompleteSpace H] in
private lemma half_sum (X Y : H →L[ℂ] H) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖((2:ℂ)⁻¹) • (X + Y)‖ ≤ 1 := by
  refine le_trans (norm_smul_le ((2:ℂ)⁻¹) (X + Y)) ?_
  rw [norm_inv,Complex.norm_two]
  linarith only [norm_add_le X Y, hX, hY]

theorem norm_wave_le {B : H →L[ℂ] H} (hb : adjoint B = B) (t : ℝ) :
    ‖wave B t‖ ≤ 1 := by
  have hp := norm_exp_le hb t
  have hn := norm_exp_le hb (-t)
  rw [Complex.ofReal_neg,neg_mul] at hn
  exact half_sum _ _ hp hn

lemma exp_shift (B : H →L[ℂ] H) (c : ℂ) (x : ℝ) :
    NormedSpace.exp (c • (B - (x:ℂ) • 1)) =
      Complex.exp (-c*x) • NormedSpace.exp (c • B) := by
  have h : c • (B - (x:ℂ) • 1) = algebraMap ℂ (H →L[ℂ] H) (-c*x) + c • B := by
    rw [Algebra.algebraMap_eq_smul_one,neg_mul,neg_smul,smul_sub,smul_smul]
    abel
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℝ (H →L[ℂ] H)
  have hc : Commute (algebraMap ℂ (H →L[ℂ] H) (-c*x)) (c • B) := Algebra.commutes _ _
  rw [h,NormedSpace.exp_add_of_commute hc,← NormedSpace.algebraMap_exp_comm,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,Complex.exp_eq_exp_ℂ]

/-- Scalar spectral translation splits each wave into its two phases. -/
theorem shift (B : H →L[ℂ] H) (x t : ℝ) :
    wave (B - (x:ℂ) • 1) t =
      ((2:ℂ)⁻¹) • (Complex.exp (-((t:ℂ)*Complex.I)*x) •
        NormedSpace.exp (((t:ℂ)*Complex.I) • B) +
        Complex.exp (((t:ℂ)*Complex.I)*x) •
        NormedSpace.exp ((-((t:ℂ)*Complex.I)) • B)) := by
  rw [wave,exp_shift,exp_shift,neg_neg]

theorem continuous_shift (B : H →L[ℂ] H) (t : ℝ) :
    Continuous (fun x : ℝ => wave (B - (x:ℂ) • 1) t) := by
  simp only [shift]
  fun_prop

end Hyponormal.Wave
