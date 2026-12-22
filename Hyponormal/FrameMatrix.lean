module

public import Hyponormal.Rectangular
public import Hyponormal.Frames

@[expose] public section


/-! # Finite matrix formula for the trace of the logarithmic derivative -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexOrder
namespace Hyponormal.Frames
open FormDet Rectangular
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (D : K →L[ℂ] H) (b : Frame K)
local notation "Op" => (H →L[ℂ] H)

private lemma packed_entry (X : Op) (i j : b.ι) :
    compression (pack D X) b.v i j = ⟪D (b.v i), X (D (b.v j))⟫_ℂ := by
  change ⟪b.v i, adjoint D (X (D (b.v j)))⟫_ℂ = _
  rw [adjoint_inner_right]

private lemma packed_mul (X Y : Op) :
    compression (pack D X) b.v * compression (pack D Y) b.v =
      compression (pack D (X * cov D b * Y)) b.v := by
  ext i j
  simp only [Matrix.mul_apply, packed_entry, mul_apply_eq_comp, cov_apply,
    map_sum, inner_sum, map_smul, inner_smul_right]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private lemma packed_trace (X : Op) :
    (Matrix.trace (compression (pack D X) b.v)).re = sumTr D b X := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, packed_entry, sumTr]

theorem sumTr_cycle (X Y : Op) :
    sumTr D b (X * cov D b * Y) = sumTr D b (Y * cov D b * X) := by
  rw [← packed_trace, ← packed_trace, ← packed_mul, ← packed_mul, Matrix.trace_mul_comm]

omit [CompleteSpace K] in
private lemma comp_add (X Y : K →L[ℂ] K) :
    compression (X + Y) b.v = compression X b.v + compression Y b.v := by
  ext i j
  simp only [compression, Matrix.of_apply, add_apply, inner_add_right, Matrix.add_apply]

omit [CompleteSpace H] in
private lemma resolve (Q C X : Op) (hq : IsUnit Q) (hc : IsUnit (Q+C)) :
    (1 - Ring.inverse (Q+C) * C) * X +
      Ring.inverse Q * C * ((1 - Ring.inverse (Q+C) * C) * X) = X := by
  rw [← one_add_mul, show 1 + Ring.inverse Q * C = Ring.inverse Q * (Q+C) by
    rw [mul_add, Ring.inverse_mul_cancel _ hq]]
  rw [mul_assoc, ← mul_assoc (Q + C), mul_sub, mul_one,
    ← mul_assoc (Q+C), Ring.mul_inverse_cancel _ hc, one_mul, add_sub_cancel_right,
    ← mul_assoc, Ring.inverse_mul_cancel _ hq, one_mul]

private lemma packed_solve (Q X : Op) (hq : IsUnit Q) (hc : IsUnit (Q + cov D b)) :
    compression (1 + pack D (Ring.inverse Q)) b.v *
      compression (pack D ((1 - Ring.inverse (Q + cov D b) * cov D b) * X)) b.v =
      compression (pack D X) b.v := by
  rw [comp_add, compression_one b.orth, Matrix.add_mul, Matrix.one_mul,
    packed_mul, ← comp_add, ← map_add, resolve _ _ _ hq hc]

/-- The finite matrix trace reduces to a sum over the frame, with no
trace or finite-dimensionality hypothesis on the ambient Hilbert spaces. -/
theorem trace_eq (Q X : Op) (hq : IsUnit Q) (hc : IsUnit (Q + cov D b))
    (ha : (compression (1 + pack D (Ring.inverse Q)) b.v).PosDef) :
    (Matrix.trace ((compression (1 + pack D (Ring.inverse Q)) b.v)⁻¹ *
      compression (pack D X) b.v)).re =
    sumTr D b ((1 - Ring.inverse (Q + cov D b) * cov D b) * X) := by
  rw [← packed_solve D b Q X hq hc, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ha.det_pos.ne'.isUnit, Matrix.one_mul, packed_trace]

end Hyponormal.Frames
