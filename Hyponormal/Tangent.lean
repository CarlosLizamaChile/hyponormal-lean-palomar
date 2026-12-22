module

public import Hyponormal.FormDet

@[expose] public section


/-! # The supporting hyperplane of the log determinant
The estimate is proved on positive definite matrices, including the
empty matrix. No commutativity between the two matrices is needed. -/
open Matrix
open scoped Matrix ComplexOrder
namespace Hyponormal.Frames

theorem tangent {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (ha : A.PosDef) (hb : B.PosDef) :
    Real.log B.det.re - Real.log A.det.re ≤ (Matrix.trace (A⁻¹ * (B - A))).re := by
  obtain ⟨C,hC⟩ := Finite.gram ha.inv.posSemidef
  have hci : IsUnit C := by
    have h := ha.inv.det_pos.ne'
    rw [hC,det_mul] at h
    exact (isUnit_iff_isUnit_det C).mpr (left_ne_zero_of_mul h).isUnit
  have hm : (Cᴴ * B * C).PosDef :=
    hb.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hci)
  have hdet : (Cᴴ * B * C).det = (A⁻¹ * B).det := by
    rw [hC,det_mul,det_mul,det_mul,det_mul]
    ring
  have hmul : A.det * (Cᴴ * B * C).det = B.det := by
    rw [hdet,←det_mul,←Matrix.mul_assoc,A.mul_nonsing_inv ha.det_pos.ne'.isUnit,Matrix.one_mul]
  have hA : 0 < A.det.re := (Complex.lt_def.mp ha.det_pos).1
  have hB : 0 < B.det.re := (Complex.lt_def.mp hb.det_pos).1
  have hr : B.det.re / A.det.re = (Cᴴ * B * C).det.re := by
    rw [div_eq_iff hA.ne',mul_comm,←FormDet.re_mul_det ha,hmul]
  rw [← Real.log_div hB.ne' hA.ne',hr,Real.log_le_iff_le_exp (Complex.lt_def.mp hm.det_pos).1,
    Matrix.mul_sub,A.nonsing_inv_mul ha.det_pos.ne'.isUnit,trace_sub,Complex.sub_re,
    hC,←trace_mul_cycle Cᴴ B C]
  simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,Finset.sum_sub_distrib,
    Matrix.one_apply_eq,Complex.one_re] using FormDet.det_trace hm

end Hyponormal.Frames
