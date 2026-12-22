module

public import Hyponormal.FrameLimit
public import Hyponormal.FrameTrace
public import Hyponormal.FrameMatrix
public import Hyponormal.Covariance
public import Hyponormal.Tangent
public import Hyponormal.TraceTransport
public import Hyponormal.ReflectionJ

@[expose] public section


/-! Concavity inequalities for the logarithm of the positive determinant.
We use the same cofinal family for both points, letting the finite
covariances converge in norm. -/
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.Frames
open FormDet Rectangular Jacobi ResolventDerivatives Determinant.Reflection
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H} {D : K →L[ℂ] H} {f : Ultrafilter (Frame K)} {B : ℝ}
  (s : TraceData D f) (hf : Full f) (hd : HSBdd D B) (hc : commutator T = D.comp (adjoint D))

def logD (T : H →L[ℂ] H) (D : K →L[ℂ] H) (z : PDE.P) :=
  Real.log (d T D z.1 ‖z.2‖)

def mult (T : H →L[ℂ] H) (D : K →L[ℂ] H) (a w : ℂ) : H →L[ℂ] H :=
  1 - Ring.inverse (Q T a w + D.comp (adjoint D)) * D.comp (adjoint D)

include hd hf in
theorem log_limit (T : H →L[ℂ] H) (a w : ℂ) (hw : w ≠ 0) :
    Tendsto (fun b : Frame K => Real.log (compression (family T D a w) b.v).det.re)
      (f : Filter (Frame K)) (𝓝 (logD T D (a,w))) := by
  have h := norm_pos_iff.mpr hw
  have h1 := J_ge_one (A T a) D h
  have h2 := J_bounded (A T a) D h hd
  simp only [family_eq T D a w hw, logD, d_eq T D a h]
  exact (tendsto_det hf h1 h2).log (zero_lt_one.trans_le (det_ge_one h1 (det_lub h2))).ne'

include hc in
theorem plus_unit (a w : ℂ) (hw : w ≠ 0) : IsUnit (Q T a w + D.comp (adjoint D)) := by
  rw [normalQ _ _ _ _ hc]
  exact (Correction.normalUnit _ (norm_pos_iff.mpr hw)).isUnit

theorem inverse_cont {X : H →L[ℂ] H} (h : IsUnit X) :
    ContinuousAt Ring.inverse X := by
  obtain ⟨u,rfl⟩ := h
  exact NormedRing.inverse_continuousAt u

include hf hd hc
theorem log_tangent (a w c z : ℂ) (hw : w ≠ 0) (hz : z ≠ 0) :
    logD T D (c,z) - logD T D (a,w) ≤ s.τ (mult T D a w * (R T c z - R T a w)) := by
  let X := R T c z - R T a w
  have hu := plus_unit hc a w hw
  have hl := cov_limit hf hd
  have hu' := hl.const_add (Q T a w)
  have hi := (inverse_cont hu).tendsto.comp hu'
  have hz' := s.lim (((hi.mul hl).const_sub 1).mul_const X)
  have h₁ := log_limit hf hd T a w hw
  have h₂ := log_limit hf hd T c z hz
  refine le_of_tendsto_of_tendsto (h₂.sub h₁) hz' ?_
  filter_upwards [hu'.eventually (Units.isOpen.eventually_mem hu)] with b hb
  have ha := compression_pos (show (family T D a w - 1).IsPositive by
    rw [family_eq T D a w hw]; exact J_ge_one _ _ _) b.orth
  have hc' := compression_pos (show (family T D c z - 1).IsPositive by
    rw [family_eq T D c z hz]; exact J_ge_one _ _ _) b.orth
  have h := tangent ha hc'
  have he : compression (family T D c z) b.v - compression (family T D a w) b.v =
      compression (pack D X) b.v := by
    ext i j
    simp only [compression,Matrix.sub_apply,Matrix.of_apply,family,X,map_sub,
      add_apply,sub_apply,inner_add_right,inner_sub_right,add_sub_add_left_eq_sub]
  rw [he] at h
  exact h.trans_eq (trace_eq D b (Q T a w) X (ResolventDerivatives.unit T a w hw) hb ha)

end Hyponormal.Frames
