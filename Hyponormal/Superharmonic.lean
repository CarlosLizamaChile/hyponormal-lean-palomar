module

public import Hyponormal.ReflectionPDE
public import Hyponormal.Rectangular
public import Hyponormal.Factor
public import Hyponormal.Oscillation
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section


noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate InnerProduct
namespace Hyponormal.Superharmonic
open Correction ResolventDerivatives Rectangular
open Determinant.Reflection

attribute [local instance] InnerProductSpace.complexToReal

section General
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "Out" => (K →L[ℂ] K)
local notation "Op" => (H →L[ℂ] H)
variable (T : H →L[ℂ] H) (D : K →L[ℂ] H) (a w : ℂ) (e : K)

/-! # Section 4. The scalar potential on the complement of the plane

This file combines the actual derivatives of the operator field with
positivity, the Hilbert space Cauchy-Schwarz inequality, and the real
second derivative rule for the logarithm. The argument for U does not
use existence, multiplicativity or differentiability of a determinant.
-/

def ev (e : K) : Out →L[ℝ] ℝ :=
  (innerSL ℝ e).comp ((ContinuousLinearMap.apply ℂ K e).restrictScalars ℝ)

omit [CompleteSpace K] in
lemma ev_inner (L : Out) : ev e L = ⟪e, L e⟫_ℝ := rfl

omit [CompleteSpace K] in
lemma ev_re (L : Out) : ev e L = (⟪e, L e⟫_ℂ).re := by
  rw [ev_inner,real_inner_eq_re_inner ℂ]
  rfl

def j (T : Op) (D : K →L[ℂ] H) (e : K) (x : PDE.P) : ℝ := ev e (family T D x.1 x.2)

lemma field_selfadj (hw : w ≠ 0) : IsSelfAdjoint (family T D a w) := by
  rw [isSelfAdjoint_iff,family,star_add,star_one,star_eq_adjoint,pack_adjoint,selfadj T a w hw]

lemma field_lower (hw : w ≠ 0) : ‖e‖^2 ≤ ev e (family T D a w) := by
  have hp := norm_pos_iff.mpr hw
  have h := defect_form (A T a) D hp e
  rw [defect_is_scaled_J, real_inner_smul_left, mul_pow] at h
  rw [family_eq T D a w hw, ev_inner, real_inner_comm _ e]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma field_positive (hw : w ≠ 0) : (family T D a w).IsPositive := by
  rw [isPositive_def']
  refine ⟨field_selfadj T D a w hw,fun v => ?_⟩
  have h := (sq_nonneg _).trans (field_lower T D a w v hw)
  rw [ev_inner,real_inner_comm _ v,real_inner_eq_re_inner ℂ] at h
  exact h

lemma inv_cauchy (L G : Out) (hp : L.IsPositive) (hLG : L * G = 1) (z : K) :
    ‖⟪e,z⟫_ℂ‖^2 ≤ ev e L * ev z G := by
  obtain ⟨U,hU,_,hu⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hp.isSelfAdjoint hp.spectrumRestricts
  have hL : L = U† * U := by rw [← star_eq_adjoint,hU.star_eq,hu]
  have hi : (U†) (U (G z)) = z := by
    change (U† * U * G) z = z
    rw [←hL, hLG, one_apply_eq_self]
  have he : ⟪e,z⟫_ℂ = ⟪U e,U (G z)⟫_ℂ := by rw [←adjoint_inner_right,hi]
  have h₁ : ev e L = ‖U e‖^2 := by
    rw [ev_inner,real_inner_eq_re_inner ℂ,hL,mul_apply_eq_comp,adjoint_inner_right,inner_self_eq_norm_sq (𝕜 := ℂ)]
  have h₂ : ev z G = ‖U (G z)‖^2 := by
    rw [ev_inner,real_inner_eq_re_inner ℂ,← inner_self_eq_norm_sq (𝕜 := ℂ),← adjoint_inner_left U,hi]
  rw [he,h₁,h₂,←mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma bound_term (L G W : Out) (hp : L.IsPositive) (hLG : L * G = 1) :
    ‖⟪e,W e⟫_ℂ‖^2 ≤ ev e L * ev e (W† * G * W) := by
  have h : ev e (W† * G * W) = ev (W e) G := by
    rw [ev_re,ev_re,mul_apply_eq_comp,mul_apply_eq_comp,adjoint_inner_right]
  rw [h]
  exact inv_cauchy e L G hp hLG _

lemma deriv_near (hw : w ≠ 0) (h k : ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (path T D a w h k) t := by
  have hu : IsUnit (Q T (a + (0:ℝ) • h) (w + (0:ℝ) • k)) := by simpa using unit T a w hw
  filter_upwards [(Q_deriv T a w h k 0).continuousAt.eventually
    (Units.isOpen.eventually_mem hu)] with t ht
  have hd := inverse_deriv (Q_deriv T a w h k t) ht
  exact ((((pack D).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd).const_add 1).differentiableAt

lemma coord_jet (hw : w ≠ 0) (h k : ℂ) :
    PDE.Jet (j T D e ∘ PDE.line (a,w) (h,k))
      (ev e (deriv (path T D a w h k) 0))
      (ev e (deriv (deriv (path T D a w h k)) 0)) := by
  let f := path T D a w h k
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (ev e ∘ f) (ev e (deriv f t)) t := by
    filter_upwards [deriv_near T D a w hw h k] with t ht
    exact (ev e).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
  refine ⟨hd.self_of_nhds, hd.mono fun _ ht => ht.differentiableAt, ?_⟩
  have hh : DifferentiableAt ℝ (deriv f) 0 := (second_path T D a w h k hw).differentiableAt
  have he : deriv (ev e ∘ f) =ᶠ[𝓝 0] (ev e ∘ deriv f) := hd.mono fun _ ht => ht.deriv
  exact ((ev e).hasFDerivAt.comp_hasDerivAt 0 hh.hasDerivAt).congr_of_eventuallyEq he

lemma xy (W : Out) :
    ev e (W + W†) ^ 2 + ev e (Complex.I • (W - W†)) ^ 2 =
    4 * ‖⟪e, W e⟫_ℂ‖^2 := by
  have he : ⟪e,(W†) e⟫_ℂ = conj ⟪e,W e⟫_ℂ := by
    rw [adjoint_inner_right, inner_conj_symm]
  rw [ev_re,ev_re,add_apply,smul_apply,sub_apply,inner_add_right,inner_smul_right,
      inner_sub_right,he,Complex.add_re,Complex.conj_re,Complex.I_mul_re,
      Complex.sub_im,Complex.conj_im,Complex.sq_norm,Complex.normSq_apply]
  ring

lemma uv (W : Out) (hw : W† = W) :
    ev e ((2*w.re) • W) ^ 2 + ev e ((2*w.im) • W) ^ 2 =
    4 * ‖⟪e, (conj w • W) e⟫_ℂ‖^2 := by
  have he : ⟪e,W e⟫_ℂ = conj ⟪e,W e⟫_ℂ := by
    rw [inner_conj_symm, ← adjoint_inner_right, hw]
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  have hzero : (⟪e,W e⟫_ℂ).im = 0 := by linarith
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,ev_re,smul_apply,inner_smul_right,
    norm_mul,RCLike.norm_conj,mul_pow ‖w‖,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.normSq_apply,hzero]
  ring

def grad2 (T : Op) (D : K →L[ℂ] H) (a w : ℂ) (e : K) : ℝ :=
  ev e (deriv (path T D a w 1 0) 0)^2 +
  ev e (deriv (path T D a w Complex.I 0) 0)^2 +
  ev e (deriv (path T D a w 0 1) 0)^2 +
  ev e (deriv (path T D a w 0 Complex.I) 0)^2

lemma gradient (hw : w ≠ 0) :
    grad2 T D a w e =
      4 * (‖⟪e, (pack D (da T 1 a w)) e⟫_ℂ‖^2 + ‖⟪e,(pack D (dw T 1 a w)) e⟫_ℂ‖^2) := by
  obtain ⟨hx,hy,hu,hv⟩ := derivatives T D a w hw
  have hs : (pack D (ds T 1 a w))† = pack D (ds T 1 a w) := by
    rw [pack_adjoint,ds_star T 1 a w hw]
  rw [grad2,hx,hy,hu,hv,add_assoc (_ + _),xy e,uv w e _ hs,dw,map_smul,mul_add]

lemma hessian_bound (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) :
    grad2 T D a w e ≤ ev e (lap T D a w) * j T D e (a,w) := by
  let L := family T D a w
  let G := invJ (A T a) D (norm_pos_iff.mpr hw)
  have hp : L.IsPositive := field_positive T D a w hw
  have hLG : L * G = 1 := by
    ext v
    dsimp only [L,G]
    rw [mul_apply_eq_comp,one_apply_eq_self,family_eq T D a w hw]
    exact J_invJ (A T a) D (Rectangular.translated_defect T D a hc) _ _
  have h := bound_term e L G ((pack D (da T 1 a w))) hp hLG
  have h' := bound_term e L G ((pack D (dw T 1 a w))) hp hLG
  rw [gradient T D a w e hw, Rectangular.laplacian_of_commutator T D a w hc hw,
    map_nsmul,map_add, nsmul_eq_mul,Nat.cast_ofNat]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ 4 by norm_num)
  rw [mul_comm, mul_add]
  exact add_le_add h h'

lemma j_pos (hw : w ≠ 0) (he : ‖e‖ = 1) : 0 < j T D e (a,w) := by
  have h := field_lower T D a w e hw
  rw [he,one_pow] at h
  exact zero_lt_one.trans_le h

lemma j_eq (hw : w ≠ 0) (he : ‖e‖ = 1) :
    b (A T a) (norm_pos_iff.mpr hw) (D e) = ‖w‖^2 * j T D e (a,w) := by
  rw [b_eq _ _ _ _ he]
  dsimp only [j]
  rw [family_eq T D a w hw,ev_inner,real_inner_comm _ e]

/-- The logarithmic entry of the inverse family has nonnegative real Laplacian. -/
theorem log_subharmonic (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) (he : ‖e‖ = 1) :
    ∃ L ≥ 0, PDE.LaplacianAt (Real.log ∘ j T D e) (a,w) L := by
  have h := PDE.laplacian_log (j_pos T D a w e hw he).ne'
    (coord_jet T D a w e hw 1 0) (coord_jet T D a w e hw Complex.I 0)
    (coord_jet T D a w e hw 0 1) (coord_jet T D a w e hw 0 Complex.I)
  refine ⟨_,?_,h⟩
  apply div_nonneg _ (sq_nonneg _)
  rw [sub_nonneg]
  have hh := hessian_bound T D a w e hc hw
  unfold lap at hh
  rw [map_add, map_add, map_add, ←add_assoc] at hh
  exact hh

/-- This real function agrees with -log b at every point off the plane. -/
def U (T : Op) (D : K →L[ℂ] H) (e : K) (x : PDE.P) : ℝ :=
  (-2) * Real.log ‖x.2‖ - Real.log (j T D e x)

theorem U_eq (hw : w ≠ 0) (he : ‖e‖ = 1) :
    U T D e (a,w) = -Real.log (b (A T a) (norm_pos_iff.mpr hw) (D e)) := by
  rw [j_eq _ _ _ _ _ hw he, scaled_log (norm_pos_iff.mpr hw) (j_pos T D a w e hw he)]
  dsimp only [U]
  ring

/-- The superharmonicity assertion of Lemma 4.1, as an inequality for
the Laplacian in the four real coordinates. -/
theorem U_superharmonic (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) (he : ‖e‖ = 1) :
    ∃ L ≤ 0, PDE.LaplacianAt (U T D e) (a,w) L := by
  obtain ⟨L,hL,hh⟩ := log_subharmonic T D a w e hc hw he
  have hl := PDE.log_harmonic (x := (a,w)) (norm_pos_iff.mpr hw)
  exact ⟨_,by linarith, (hl.scale (-2)).sub hh⟩


/-! ## Smoothness and comparison with the regularized least-squares definition -/

open scoped ContDiff

theorem field_smooth (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : PDE.P => family T D x.1 x.2) (a,w) := by
  let S : ℂ →L[ℝ] Op := ((1 : ℂ →L[ℂ] ℂ).smulRight (1:Op)).restrictScalars ℝ
  have h₁ : ContDiffAt ℝ ∞ (fun x : PDE.P => A T x.1) (a,w) := by
    simp only [A,Algebra.algebraMap_eq_smul_one]
    exact (S.contDiff.contDiffAt.comp (a,w) contDiff_fst.contDiffAt).sub contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞ (fun x : PDE.P => (A T x.1)†) (a,w) := by
    simp only [A,Algebra.algebraMap_eq_smul_one,map_sub,map_smulₛₗ,
      show adjoint (1:Op) = 1 from adjoint_id]
    have hh : ContDiffAt ℝ ∞ (fun x : PDE.P => conj x.1) (a,w) :=
      Complex.conjCLE.contDiff.contDiffAt.comp (a,w) contDiff_fst.contDiffAt
    exact (S.contDiff.contDiffAt.comp (a,w) hh).sub contDiffAt_const
  have hq : ContDiffAt ℝ ∞ (fun x : PDE.P => Q T x.1 x.2) (a,w) :=
    (h₁.mul h₂).add ((contDiff_snd.contDiffAt.norm_sq ℂ).smul contDiffAt_const)
  have hi : ContDiffAt ℝ ∞ Ring.inverse (Q T a w) :=
    contDiffAt_ringInverse ℝ (unit T a w hw).unit
  exact contDiffAt_const.add (((pack D).restrictScalars ℝ).contDiff.contDiffAt.comp (a,w) (hi.comp (a,w) hq))

theorem U_smooth (hw : w ≠ 0) (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ (U T D e) (a,w) := by
  have hj : ContDiffAt ℝ ∞ (j T D e) (a,w) :=
    (ev e).contDiff.contDiffAt.comp (a,w) (field_smooth T D a w hw)
  have h₁ : ContDiffAt ℝ ∞ (fun x : PDE.P => ‖x.2‖) (a,w) :=
    contDiff_snd.contDiffAt.norm ℂ hw
  exact (contDiffAt_const.mul (h₁.log (norm_pos_iff.mpr hw).ne')).sub
    (hj.log (j_pos T D a w e hw he).ne')

lemma j_oscillation (hw : w ≠ 0) (he : ‖e‖ = 1) :
    j T D e (a,w) = Oscillation.j T a (norm_pos_iff.mpr hw) (D e) := by
  apply mul_left_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  rw [← j_eq T D a w e hw he, Oscillation.b_j]

theorem U_continuous (he : ‖e‖ = 1) :
    ContinuousOn (U T D e) {x | 0 < ‖x.2‖} := by
  rintro ⟨a',w'⟩ hw
  exact (U_smooth T D a' w' e (norm_pos_iff.mp hw) he).continuousAt.continuousWithinAt

theorem U_pairs (hc : commutator T = D.comp (D†)) (he : ‖e‖ = 1) :
    MeanPairs (U T D e) {x | 0 < ‖x.2‖} := by
  apply PDE.meanPairs_of_laplacian (isOpen_lt continuous_const continuous_snd.norm)
    (U_continuous T D e he)
  rintro ⟨a',w'⟩ hw
  exact U_superharmonic T D a' w' e hc (norm_pos_iff.mp hw) he

theorem U_mono (he : ‖e‖ = 1) {v : ℂ} (hw : w ≠ 0) (hle : ‖w‖ ≤ ‖v‖) :
    U T D e (a,v) ≤ U T D e (a,w) := by
  have hp := norm_pos_iff.mpr hw
  have hv := hp.trans_le hle
  rw [U_eq _ _ _ _ _ (norm_pos_iff.mp hv) he,U_eq _ _ _ _ _ hw he]
  exact Oscillation.U_antitone T (D e) a hp hv hle

theorem U_estimates (he : ‖e‖ = 1) (hw : w ≠ 0) (hr : ‖w‖ ≤ 1) :
    -Real.log (1+‖D e‖^2) ≤ U T D e (a,w) ∧ U T D e (a,w) ≤ Real.log (1/‖w‖^2) := by
  rw [U_eq _ _ _ _ _ hw he]
  exact Oscillation.log_estimates_norm T (D e) a _ hr

theorem U_estimates_of_entry (he : ‖e‖ = 1) (hw : w ≠ 0) (hr : ‖w‖ ≤ 1) {Λ : ℝ}
    (h : j T D e (a,w) ≤ 1 + Λ / ‖w‖^2) :
    -Real.log (1+Λ) ≤ U T D e (a,w) ∧ U T D e (a,w) ≤ Real.log (1/‖w‖^2) := by
  rw [U_eq _ _ _ _ _ hw he]
  rw [j_oscillation T D a w e hw he] at h
  exact Oscillation.log_estimates T (D e) a _ hr h

theorem U_oscillation (he : ‖e‖ = 1) (hw : w ≠ 0) {z v : ℂ} {κ : ℝ}
    (hk : 0 ≤ κ) (hk1 : κ < 1) (h : ‖z-a‖^2 + ‖v-w‖^2 ≤ (κ*‖w‖)^2) :
    |U T D e (z,v) - U T D e (a,w)| ≤ -4 * Real.log (1-κ) := by
  have hp := norm_pos_iff.mpr hw
  have hclose : ‖z-a‖^2 + (‖v‖-‖w‖)^2 ≤ (κ*‖w‖)^2 := by
    apply le_trans _ h
    refine add_le_add le_rfl ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le v w) 2
  have hv : v ≠ 0 := by
    intro h0
    rw [h0,norm_zero,zero_sub,neg_sq] at hclose
    have hsq := pow_lt_pow_left₀ (mul_lt_of_lt_one_left hp hk1)
      (mul_nonneg hk hp.le) (by decide : (2:ℕ) ≠ 0)
    linarith only [hclose,hsq,sq_nonneg ‖z-a‖]
  rw [U_eq _ _ _ _ _ hv he,U_eq _ _ _ _ _ hw he]
  exact Oscillation.log_b_bound T (D e) hp (norm_pos_iff.mpr hv) hk hk1 hclose

end General

/-! ## Equality for a one-dimensional defect space

For a column D the determinant equals the entry j, and the logarithm is
harmonic. The two Cauchy-Schwarz inequalities are then equalities. -/

section Column
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (D : ℂ →L[ℂ] H) (a w : ℂ)

lemma column_cauchy (L G : ℂ →L[ℂ] ℂ) (hp : L.IsPositive) (hLG : L * G = 1) (z : ℂ) :
    ‖⟪(1:ℂ),z⟫_ℂ‖^2 = ev 1 L * ev z G := by
  have h₁ : (ev 1 L : ℂ) = L 1 := by
    have h := ((isPositive_iff_complex L).mp hp 1).1
    rw [← inner_conj_symm] at h
    rw [ev_re]
    simp only [RCLike.inner_apply, map_one, mul_one, RCLike.re_to_complex, Complex.conj_re] at h ⊢
    have hi := congrArg Complex.im h
    rw [Complex.ofReal_im, Complex.conj_im] at hi
    exact Complex.ext (by simp) (by simp;linarith)
  have he : (ev 1 L) • (G z) = z := by
    have h : L (G z) = z := by
      change (L * G) z = z
      rw [hLG,one_apply_eq_self]
    rw [Complex.real_smul,h₁,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one,h]
  rw [ev_inner z,← real_inner_smul_right,he,real_inner_self_eq_norm_sq,
    RCLike.inner_apply,map_one,mul_one]

lemma column_term (L G W : ℂ →L[ℂ] ℂ) (hp : L.IsPositive) (hLG : L * G = 1) :
    ‖⟪(1:ℂ),W 1⟫_ℂ‖^2 = ev 1 L * ev 1 (W† * G * W) := by
  have h : ev 1 (W† * G * W) = ev (W 1) G := by
    rw [ev_re,ev_re,mul_apply_eq_comp,mul_apply_eq_comp,adjoint_inner_right]
  rw [h]
  exact column_cauchy L G hp hLG _

lemma column_equality (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) :
    grad2 T D a w 1 = ev 1 (lap T D a w) * j T D 1 (a,w) := by
  let L := family T D a w
  let G := invJ (A T a) D (norm_pos_iff.mpr hw)
  have hp : L.IsPositive := field_positive T D a w hw
  have hLG : L * G = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    dsimp only [L,G]
    rw [mul_apply_eq_comp,one_apply_eq_self,family_eq T D a w hw]
    exact J_invJ (A T a) D (Rectangular.translated_defect T D a hc) _ _
  have h := column_term L G (pack D (da T 1 a w)) hp hLG
  have h' := column_term L G (pack D (dw T 1 a w)) hp hLG
  rw [gradient T D a w 1 hw, Rectangular.laplacian_of_commutator T D a w hc hw,
    map_nsmul,map_add,nsmul_eq_mul,Nat.cast_ofNat,h,h',←mul_add,mul_assoc (4:ℝ)]
  rw [mul_comm (ev 1 L)]
  rfl

/-- In one dimension the scalar logarithmic determinant is harmonic
without any trace or differentiability assumptions. -/
theorem column_harmonic (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) :
    PDE.HarmonicAt (Real.log ∘ j T D 1) (a,w) := by
  have h := PDE.laplacian_log (j_pos T D a w 1 hw norm_one).ne'
    (coord_jet T D a w 1 hw 1 0) (coord_jet T D a w 1 hw Complex.I 0)
    (coord_jet T D a w 1 hw 0 1) (coord_jet T D a w 1 hw 0 Complex.I)
  have hh := column_equality T D a w hc hw
  unfold lap grad2 at hh
  rw [map_add,map_add,map_add,←add_assoc] at hh
  rw [hh,sub_self,zero_div] at h
  exact h

theorem column_U_harmonic (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) :
    PDE.HarmonicAt (U T D 1) (a,w) := by
  have hl := PDE.log_harmonic (x := (a,w)) (norm_pos_iff.mpr hw)
  have h := (hl.scale (-2)).sub (column_harmonic T D a w hc hw)
  rw [mul_zero,sub_zero] at h
  exact h

lemma column_det (L : ℂ →L[ℂ] ℂ) :
    (LinearMap.det L.toLinearMap).re = ev 1 L := by
  have h : L.toLinearMap = L 1 • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    apply LinearMap.ext
    intro c
    change L c = L 1 • c
    rw [smul_eq_mul,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]
  rw [h,LinearMap.det_smul, LinearMap.det_id,Module.finrank_self,pow_one,mul_one,
    ev_re,RCLike.inner_apply,map_one (starRingEnd ℂ),mul_one]

theorem column_logdet_harmonic (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) :
    PDE.HarmonicAt (fun x =>
      Real.log (LinearMap.det (family T D x.1 x.2).toLinearMap).re) (a,w) := by
  simp only [column_det]
  exact column_harmonic T D a w hc hw
end Column


end Hyponormal.Superharmonic
