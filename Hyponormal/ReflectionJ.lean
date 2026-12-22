module

public import Hyponormal.FormDet
public import Hyponormal.ReflectionPDE
public import Hyponormal.SlowSet

@[expose] public section


/-! # Reflection for the actual regularized operator family

This module derives continuity and the two-radii and Schur inequalities
from a Hilbert--Schmidt bound, the growth condition and harmonicity of
the log of the supremum of orthonormal compression determinants.
-/
open Matrix Filter Topology ContinuousLinearMap
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Hyponormal.FormDet
open Correction
attribute [local instance] InnerProductSpace.complexToReal
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {n : Type} [Fintype n] [DecidableEq n]
variable (P Q T : H →L[ℂ] H) (D : F →L[ℂ] H) {r R L : ℝ}

lemma det_perturb {A B Z : Matrix n n ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (hbone : (B-1).PosSemidef) (hz : Z.PosSemidef) (h : (B+Z-A).PosSemidef) :
    A.det.re ≤ B.det.re * Real.exp (∑ i, (Z i i).re) := by
  obtain ⟨V,rfl⟩ := Finite.gram hz
  have hm := Finite.det_mono ha h
  rw [Finite.det_update hb] at hm
  have hd := Finite.inv_antitone PosDef.one hb hbone
  rw [show (1 : Matrix n n ℂ)⁻¹ = 1 by exact Matrix.inv_eq_left_inv (Matrix.one_mul _)] at hd
  have hh := hd.conjTranspose_mul_mul_same V
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one] at hh
  have h1 : Finite.perturb B V ≤ (1+V*Vᴴ).det := by
    rw [Finite.perturb,det_one_add_mul_comm V Vᴴ]
    apply Finite.det_mono (PosDef.one.add_posSemidef
      (hb.inv.posSemidef.conjTranspose_mul_mul_same V))
    rwa [add_sub_add_left_eq_sub]
  have ht := det_trace (PosDef.one.add_posSemidef hz)
  simp only [Matrix.add_apply,Matrix.one_apply_eq,Complex.add_re,Complex.one_re,
    add_sub_cancel_left] at ht
  have h' := (Complex.le_def.mp (hm.trans (mul_le_mul_of_nonneg_left h1 hb.det_pos.le))).1
  rw [re_mul_det hb] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left ht (Complex.lt_def.mp hb.det_pos).1.le)

def delta (hr : 0 < r) (hR : 0 < R) :=
  ‖resolvent (adjoint P) hr - resolvent (adjoint Q) hR‖

def extra (D : F →L[ℂ] H) (c : ℝ) : F →L[ℂ] F :=
  c • ((adjoint D).comp D)

lemma extra_eq (c : ℝ) (x : F) :
    ⟪extra D c x,x⟫_ℂ = (↑(c * ‖D x‖^2) : ℂ) := by
  rw [extra, _root_.smul_apply,ContinuousLinearMap.comp_apply,← Complex.coe_smul,inner_smul_left,
    Complex.conj_ofReal,adjoint_inner_left, Complex.ofReal_mul, Complex.ofReal_pow]
  exact congrArg ((c:ℂ) * ·) (inner_self_eq_norm_sq_to_K (D x))

lemma extra_pos {c : ℝ} (hc : 0 ≤ c) : (extra D c).IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  rw [extra_eq]
  exact ⟨rfl,show 0 ≤ c * ‖D x‖^2 from by positivity⟩

lemma extra_order (hr : 0 < r) (hR : 0 < R) :
    (J Q D hR + extra D (delta P Q hr hR) - J P D hr).IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  rw [_root_.sub_apply,_root_.add_apply,inner_sub_left,
    inner_add_left,J_inner,J_inner,extra_eq,← Complex.ofReal_add,← Complex.ofReal_sub]
  refine ⟨rfl,?_⟩
  let W := resolvent (adjoint P) hr - resolvent (adjoint Q) hR
  have h := (real_inner_le_norm (W (D x)) (D x)).trans
    (mul_le_mul_of_nonneg_right (W.le_opNorm (D x)) (norm_nonneg _))
  rw [real_inner_eq_re_inner ℂ] at h
  unfold W at h
  rw [_root_.sub_apply,inner_sub_left,res_inner,res_inner,← Complex.ofReal_sub,
      mul_assoc,← sq] at h
  change energy (adjoint P) r _ - energy (adjoint Q) R _ ≤
    delta P Q hr hR * ‖D x‖^2 at h
  change 0 ≤ ‖x‖^2 + energy (adjoint Q) R _ + delta P Q hr hR * ‖D x‖^2 -
    (‖x‖^2 + energy (adjoint P) r _)
  linarith only [h]

theorem det_change (hr : 0 < r) (hR : 0 < R) (hd : HSBdd D L) :
    det (J P D hr) ≤ det (J Q D hR) * Real.exp (delta P Q hr hR * L) := by
  have h₁ := J_ge_one P D hr
  have h₂ := J_ge_one Q D hR
  have hdb := det_lub (J_bounded Q D hR hd)
  apply (det_lub (J_bounded P D hr hd)).2
  rintro _ ⟨ι,fi,di,f,hf,rfl⟩
  have hz : 0 ≤ delta P Q hr hR := norm_nonneg _
  have hz' := gram_pos (extra_pos D hz) f
  have he := gram_pos (extra_order P Q D hr hR) f
  have ho : (compression (J Q D hR) f + compression (extra D (delta P Q hr hR)) f -
      compression (J P D hr) f).PosSemidef := by
    convert he using 1
    ext i j
    simp [compression,inner_sub_right,inner_add_right]
  refine (det_perturb (compression_pos h₁ hf) (compression_pos h₂ hf) (compression_ge_one h₂ hf)
    hz' ho).trans ?_
  apply mul_le_mul (hdb.1 (section_mem (J Q D hR) hf)) _ (Real.exp_pos _).le
    (zero_le_one.trans (det_ge_one h₂ hdb))
  apply Real.exp_le_exp.mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left (hd f hf) hz)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change (⟪f i,extra D _ (f i)⟫_ℂ).re ≤ _
  have had : adjoint (extra D (delta P Q hr hR)) = extra D (delta P Q hr hR) := (extra_pos D hz).isSelfAdjoint
  rw [← adjoint_inner_left,had,extra_eq,Complex.ofReal_re]

def resol (T : H →L[ℂ] H) (x : ℂ × ℝ) :=
  Ring.inverse (normalOp (adjoint (A T x.1)) x.2)

lemma resol_eq (a : ℂ) (hr : 0 < r) :
    resol T (a,r) = resolvent (adjoint (A T a)) hr :=
  Ring.inverse_unit (normalUnit _ hr)

lemma normal_cont : Continuous (fun y : ℂ × ℝ => normalOp (adjoint (A T y.1)) y.2) := by
  have ha : Continuous (fun y : ℂ × ℝ => A T y.1) := by
    simp only [A,Algebra.algebraMap_eq_smul_one]
    exact (continuous_fst.smul continuous_const).sub continuous_const
  have hh : Continuous (fun y : ℂ × ℝ => adjoint (A T y.1)) := adjoint.continuous.comp ha
  unfold normalOp
  simp_rw [adjoint_adjoint]
  exact (ha.clm_comp hh).add ((continuous_snd.pow 2).smul continuous_const)

lemma inv_cont {B : Type*} [NormedRing B] [CompleteSpace B] {X : Type*} [TopologicalSpace X]
    {f : X → B} {x : X} (hc : ContinuousAt f x) (hu : IsUnit (f x)) :
    ContinuousAt (fun y => Ring.inverse (f y)) x := by
  have hi : ContinuousAt Ring.inverse (f x) := by
    obtain ⟨u,hu⟩ := hu
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact hi.comp hc

lemma resol_cont (x : ℂ × ℝ) (hx : 0 < x.2) : ContinuousAt (resol T) x := by
  unfold resol
  apply inv_cont (normal_cont T).continuousAt
  exact (normalUnit (adjoint (A T x.1)) hx).isUnit

/-- Real-variable extension on which only the positive radii are used. -/
def d (T : H →L[ℂ] H) (D : F →L[ℂ] H) (a : ℂ) (t : ℝ) :=
  if ht : 0 < t then det (J (A T a) D ht) else 1

lemma d_eq (a : ℂ) (hr : 0 < r) : d T D a r = det (J (A T a) D hr) := dite_eq_left hr

set_option maxHeartbeats 1000000 in
theorem d_continuous (hd : HSBdd D L) :
    ContinuousOn (fun y : ℂ × ℝ => d T D y.1 y.2) {y | 0 < y.2} := by
  intro x hx
  change 0 < x.2 at hx
  apply ContinuousAt.continuousWithinAt
  have ht : Tendsto (fun y => Real.exp (‖resol T y - resol T x‖ * L)) (𝓝 x) (𝓝 1) := by
    have hh := Real.continuous_exp.continuousAt.comp
      (((resol_cont T x hx).sub continuousAt_const).norm.mul continuousAt_const :
        ContinuousAt (fun y => ‖resol T y - resol T x‖ * L) x)
    simpa [ContinuousAt,Function.comp_def] using hh
  let d₀ := d T D x.1 x.2
  have hl := (tendsto_const_nhds (x := d₀)).div ht one_ne_zero
  have hu := ht.const_mul d₀
  rw [div_one] at hl
  rw [mul_one] at hu
  have he : ∀ᶠ y : ℂ × ℝ in 𝓝 x, 0 < y.2 :=
    continuousAt_snd.eventually (lt_mem_nhds hx)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [he] with y hy
    change d₀ / Real.exp (‖resol T y - resol T x‖ * L) ≤ d T D y.1 y.2
    unfold d₀
    rw [div_le_iff₀ (Real.exp_pos _), d_eq T D _ hx, d_eq T D _ hy, norm_sub_rev]
    change det (J (A T x.1) D hx) ≤ det (J (A T y.1) D hy) *
      Real.exp (‖resol T (x.1,x.2) - resol T (y.1,y.2)‖ * L)
    rw [resol_eq T _ hx,resol_eq T _ hy]
    exact det_change _ _ _ hx hy hd
  · filter_upwards [he] with y hy
    change d T D y.1 y.2 ≤ d₀ * Real.exp (‖resol T (y.1,y.2) - resol T (x.1,x.2)‖ * L)
    unfold d₀
    rw [d_eq T D _ hx, d_eq T D _ hy, resol_eq T _ hx,resol_eq T _ hy]
    exact det_change _ _ _ hy hx hd

open Determinant.Reflection

def Growth (T : H →L[ℂ] H) (D : F →L[ℂ] H) (Λ : ℝ) : Prop :=
  ∀ a t, 0 < t → t ≤ 1 → d T D a t ≤ 1 + Λ/t^2

def HarmonicLog (T : H →L[ℂ] H) (D : F →L[ℂ] H) : Prop :=
  ∀ x : PDE.P, 0 < ‖x.2‖ → PDE.HarmonicAt (fun z => Real.log (d T D z.1 ‖z.2‖)) x

variable {Λ : ℝ}

/-- First inequality of Lemma 4.2 with no separate decay or continuity
assumption on the determinant. -/
theorem two_radii_of_pde (hd : HSBdd D L) (hg : Growth T D Λ) (hp : HarmonicLog T D)
    (a : ℂ) (hr : 0 < r) (hle : r ≤ R) :
    r^2 * det (J (A T a) D hr) ≤ R^2 * det (J (A T a) D (hr.trans_le hle)) := by
  have hl : 0 ≤ L := by
    have hv := hd (fun _ : Fin 0 => (0 : F))
      (orthonormal_iff_ite.mpr (fun i => Fin.elim0 i))
    simpa using hv
  rw [← d_eq T D, ← d_eq T D]
  refine PDE.determinant_two_radii (norm_nonneg T) hl ?_ hg ?_
    (d_continuous T D hd) hp a hr hle
  · intro z t ht
    rw [d_eq T D _ ht]
    exact det_ge_one (J_ge_one _ _ ht) (det_lub (J_bounded _ D ht hd))
  · intro z t ht
    rw [d_eq T D _ ht]
    exact (J_decay D T z ht hd).2

theorem reflection (hd : HSBdd D L) (hg : Growth T D Λ) (hp : HarmonicLog T D)
    {e : F} (he : ‖e‖ = 1) (a : ℂ) (hr : 0 < r) (hR : 0 < R) (hle : r ≤ R) :
    let P := A T a
    (0 ≤ k (J P D hr) e - k (J P D hR) e ∧
      k (J P D hr) e - k (J P D hR) e ≤ Real.log (b P hR (D e) / b P hr (D e))) ∧
    ∀ x : F, K (J P D hR) e x ≤ K (J P D hr) e x ∧
      K (J P D hr) e x ≤ (b P hR (D e) / b P hr (D e)) * K (J P D hR) e x :=
  J_two_radii _ D he hr hR hle (J_bounded _ D hr hd) (J_bounded _ D hR hd)
    (two_radii_of_pde T D hd hg hp a hr hle)

open Selection.Stopping

def dyadicK (T : H →L[ℂ] H) (D : F →L[ℂ] H) (e : F) (n : ℕ) (a : ℂ) :=
  k (J (A T a) D (rad_pos n)) e

theorem reflected (hd : HSBdd D L) (hg : Growth T D Λ) (hp : HarmonicLog T D)
    {e : F} (he : ‖e‖ = 1) : Plane.Reflected T (D e) (dyadicK T D e) := by
  intro n a
  rw [Oscillation.weight_eq_b, Oscillation.weight_eq_b]
  exact (reflection T D hd hg hp he a (rad_pos (n+1)) (rad_pos n) (rad_anti (Nat.le_succ n))).1

theorem common_centres (hd : HSBdd D L) (hg : Growth T D Λ) (hp : HarmonicLog T D)
    {e : F} (he : ‖e‖ = 1) {q : ℂ} (hr : 0 < r) (hrR : r < R)
    (hf : Plane.LocalFormula T (D e) q R) (hdiv : Plane.Diverges T (D e) q r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E N, IsCompact E ∧ E ⊆ spectrum ℂ T ∧ 0 < Gaussian.area E ∧
      Plane.Slow T (D e) E N ε ∧ ∀ a ∈ E, ∀ n ≥ N,
      0 ≤ dyadicK T D e (n+1) a - dyadicK T D e n a ∧
      dyadicK T D e (n+1) a - dyadicK T D e n a ≤ ε :=
  Plane.corollary_5_2 hr hrR hf hdiv (reflected T D hd hg hp he) hε

end Hyponormal.FormDet
