module

public import Hyponormal.LogTangent
public import Hyponormal.FrameCycle
public import Hyponormal.Squeeze

@[expose] public section


/-! Jacobi's identity from the two finite-section tangent inequalities,
and the harmonicity in Lemma 4.1 for an arbitrary defect space. -/
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.Frames
open FormDet Rectangular Jacobi ResolventDerivatives Determinant.Reflection
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H} {D : K →L[ℂ] H} {f : Ultrafilter (Frame K)} {B : ℝ}
  (s : TraceData D f) (hf : Full f) (hd : HSBdd D B) (hc : commutator T = D.comp (adjoint D))

include hf hd hc
set_option maxHeartbeats 1400000 in
theorem derivative (a w h k : ℂ) (hw : w ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (logD T D ∘ PDE.line (a,w) (h,k))
      (s.tr (current (path T D a w h k) t)) t := by
  let u (t : ℝ) := a + t • h
  let v (t : ℝ) := w + t • k
  let m (t : ℝ) := mult T D (u t) (v t)
  let p (t : ℝ) := s.τ.comp (ContinuousLinearMap.mul ℝ (H →L[ℂ] H) (m t))
  have cv : Continuous v := continuous_const.add (continuous_id.smul continuous_const)
  have hn : ∀ᶠ t : ℝ in 𝓝 0, v t ≠ 0 := cv.continuousAt.eventually_ne (by simpa [v] using hw)
  filter_upwards [hn, current_factored T D a w h k hc hw] with t ht he
  have dr : DifferentiableAt ℝ (ra T a w h k) t :=
    (inverse_deriv (Q_deriv T a w h k t) (ResolventDerivatives.unit T (u t) (v t) ht)).differentiableAt
  have cm : ContinuousAt m t := by
    have cQ := ((Q_deriv T a w h k t).add_const (D.comp (adjoint D))).continuousAt
    have ci : ContinuousAt (fun r => Ring.inverse (Q T (u r) (v r) + D.comp (adjoint D))) t :=
      (inverse_cont (plus_unit hc (u t) (v t) ht)).tendsto.comp cQ
    exact continuousAt_const.sub (ci.mul continuousAt_const)
  rw [he]
  change HasDerivAt _ (s.tr (pack D (factor T D a w h k t))) _
  rw [s.eq]
  refine slope_squeeze (logD T D ∘ PDE.line (a,w) (h,k)) (ra T a w h k)
    p t dr (left_cont s.τ cm) ?_
  filter_upwards [cv.continuousAt.eventually_ne ht] with r hr
  have h1 := log_tangent s hf hd hc (u t) (v t) (u r) (v r) ht hr
  have h2 := log_tangent s hf hd hc (u r) (v r) (u t) (v t) hr ht
  refine ⟨?_,h1⟩
  change s.τ (m r * (R T (u r) (v r) - R T (u t) (v t))) ≤
    logD T D (u r,v r) - logD T D (u t,v t)
  rw [← neg_sub (R T (u t) (v t)), mul_neg, map_neg, ← neg_sub (logD T D (u t,v t))]
  exact neg_le_neg h2

omit hf in
/-- The harmonicity involves the supremum of finite compressions as defined,
without a trace, Jacobi formula or regularity assumption as an input. -/
theorem harmonic_log : HarmonicLog T D := by
  obtain ⟨g,hg⟩ := exists_full K
  obtain ⟨t⟩ := trace_exists D g hd
  rintro ⟨a,w⟩ hw
  have h : w ≠ 0 := norm_pos_iff.mp hw
  exact harmonic_of_trace T D a w hc h t.tr t.τ t.eq (logD T D)
    (fun x y => derivative t hg hd hc a w x y h)
    (trace_cycle t hg hd hc a w h _) (trace_cycle t hg hd hc a w h _)

end Hyponormal.Frames
