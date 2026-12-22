module

public import Hyponormal.TraceTransport
public import Hyponormal.FrameMatrix
public import Hyponormal.FrameTrace
public import Hyponormal.Covariance

@[expose] public section


/-! # Cyclicity for the two products in Jacobi's formula -/
noncomputable section
open Filter Topology ContinuousLinearMap
namespace Hyponormal.Frames
open Rectangular
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {D : K →L[ℂ] H} {f : Ultrafilter (Frame K)}

/-- Pass the cyclic identity on the finite frames to the limit.
The trace is only taken on products of the form D† X D. -/
theorem trace_pack_cycle (s : TraceData D f) (hf : Full f) {B : ℝ}
    (hd : FormDet.HSBdd D B) (X Y : H →L[ℂ] H) :
    s.tr (pack D X * pack D Y) = s.tr (pack D Y * pack D X) := by
  have hp (A C : H →L[ℂ] H) :
      pack D A * pack D C = pack D (A * D.comp (adjoint D) * C) := by
    ext x
    rfl
  rw [hp, hp, s.eq, s.eq]
  have h := cov_limit hf hd
  have h₁ := s.lim ((h.const_mul X).mul_const Y)
  have h₂ := s.lim ((h.const_mul Y).mul_const X)
  exact tendsto_nhds_unique (h₁.congr fun b => sumTr_cycle D b X Y) h₂

theorem trace_cycle (s : TraceData D f) (hf : Full f) {B : ℝ}
    (hd : FormDet.HSBdd D B) (hc : commutator T = D.comp (adjoint D))
    (a w : ℂ) (hw : w ≠ 0) (X : H →L[ℂ] H) :
    Jacobi.Cycle s.tr (Jacobi.L T D a w) (pack D X) (adjoint (pack D X)) := by
  rw [Jacobi.Cycle, Jacobi.L, Jacobi.inv_factor T D a w hc hw, pack_adjoint,
    mul_assoc (_ * _), mul_assoc (_ * _)]
  simp only [Jacobi.prod]
  exact trace_pack_cycle s hf hd _ _

end Hyponormal.Frames
