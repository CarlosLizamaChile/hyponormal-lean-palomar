module

public import Hyponormal.Rectangular
public import Hyponormal.ReflectionPDE

@[expose] public section


/-! # From Jacobi's derivative formula to the two-radius bound

Only two products need cyclicity. No continuity of the trace in operator
norm, and no trace rule for arbitrary bounded operators, are assumed.
The remaining analytic hypotheses concern the actual currents of the
four-dimensional family. -/
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate InnerProduct
namespace Hyponormal.Jacobi
open Correction ResolventDerivatives Rectangular Determinant.Reflection

section Cyclic
variable {S : Type*} [NormedRing S] [NormedAlgebra ℂ S]

def quad (L X : S) := L * X * L * X

omit [NormedAlgebra ℂ S] in
def Cycle (tr : S →+ ℝ) (L X Y : S) : Prop :=
  tr (L * X * L * Y) = tr (L * Y * L * X)

lemma pair (tr : S →+ ℝ) (L X Y : S) (cy : Cycle tr L X Y) :
    tr (quad L (X+Y)) + tr (quad L (Complex.I • (X-Y))) =
    tr (L * ((4:ℕ) • (Y * L * X))) := by
  have h : quad L (X+Y) + quad L (Complex.I • (X-Y)) =
      (L * X * L * Y + L * Y * L * X) + (L * X * L * Y + L * Y * L * X) := by
    unfold quad
    simp only [mul_smul_comm,smul_mul_assoc,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
    noncomm_ring
  unfold Cycle at cy
  rw [← map_add,h,mul_smul_comm,map_add,map_add,cy,map_nsmul,← mul_assoc,← mul_assoc]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  ring
end Cyclic

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "Op" => (H →L[ℂ] H)
local notation "Out" => (K →L[ℂ] K)
variable (T : H →L[ℂ] H) (D : K →L[ℂ] H) (a w h k : ℂ)

lemma uv (hw : w ≠ 0) :
    let U := pack D (dw T 1 a w)
    deriv (path T D a w 0 1) 0 = U + U† ∧
    deriv (path T D a w 0 Complex.I) 0 = Complex.I • (U - U†) := by
  obtain ⟨-,-,x,y⟩ := derivatives T D a w hw
  dsimp only
  have e : Complex.I * (conj w - w) = ((2*w.im:ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [x,y,pack_adjoint,dw,map_smulₛₗ adjoint,ds_star T 1 a w hw,starRingEnd_self_apply,
    map_smul,map_smul,← add_smul,← sub_smul,smul_smul,e,add_comm (conj w),
    Complex.add_conj,Complex.coe_smul,Complex.coe_smul]
  exact ⟨rfl,rfl⟩

/-- A genuine logarithmic derivative along one real line. -/
def current (f : ℝ → Out) (t : ℝ) := Ring.inverse (f t) * deriv f t

lemma current_deriv {f : ℝ → Out} (hu : IsUnit (f 0)) (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ (deriv f) 0) :
    let L := Ring.inverse (f 0)
    HasDerivAt (current f) (L * deriv (deriv f) 0 - quad L (deriv f 0)) 0 := by
  dsimp only
  convert (inverse_deriv hf.hasDerivAt hu).mul hg.hasDerivAt using 1
  · rfl
  · unfold quad
    noncomm_ring

def L (T : Op) (D : K →L[ℂ] H) (a w : ℂ) := Ring.inverse (family T D a w)

lemma inverse_eq (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) :
    IsUnit (family T D a w) ∧ L T D a w = invJ (A T a) D (norm_pos_iff.mpr hw) := by
  have ht := norm_pos_iff.mpr hw
  have comm := Rectangular.translated_defect T D a hc
  let u : Outˣ := ⟨J (A T a) D ht, invJ (A T a) D ht,
    ContinuousLinearMap.ext (J_invJ _ _ comm ht),
    ContinuousLinearMap.ext (invJ_J _ _ comm ht)⟩
  rw [L,family_eq T D a w hw]
  exact ⟨u.isUnit,Ring.inverse_unit u⟩

def coeff (L : Out) (f : ℝ → Out) :=
  L * deriv (deriv f) 0 - quad L (deriv f 0)

variable (tr : (K →L[ℂ] K) →+ ℝ) (V : PDE.P → ℝ)

/-- Only pointwise Jacobi differentiation, moving the derivative
through the trace along these curves and two applications of cyclicity.
The trace may be any additive extension from its ideal. -/
structure Data (T : Op) (D : K →L[ℂ] H) (a w : ℂ) (tr : Out →+ ℝ) (V : PDE.P → ℝ) : Prop where
  jacobi : ∀ h k : ℂ, ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (V ∘ PDE.line (a,w) (h,k))
    (tr (current (path T D a w h k) t)) t
  transport : ∀ h k : ℂ, ∀ B : Out, HasDerivAt (current (path T D a w h k)) B 0 →
    HasDerivAt (fun t => tr (current (path T D a w h k) t)) (tr B) 0
  cyc_a : let Z := pack D (da T 1 a w)
          Cycle tr (L T D a w) Z (Z†)
  cyc_w : let U := pack D (dw T 1 a w)
          Cycle tr (L T D a w) U (U†)

variable (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) (hdata : Data T D a w tr V)
include hc hw hdata

lemma directional :
    PDE.Second (V ∘ PDE.line (a,w) (h,k)) (tr (coeff (L T D a w) (path T D a w h k))) := by
  have hu : IsUnit (path T D a w h k 0) := by
    simpa only [path,zero_smul,add_zero] using (inverse_eq T D a w hc hw).1
  have hd := current_deriv hu (first T D a w h k hw).differentiableAt
    (second_path T D a w h k hw).differentiableAt
  refine ⟨_, hdata.jacobi h k, hdata.transport h k _ ?_⟩
  simpa only [path,zero_smul,add_zero,L,coeff] using hd

/-- Actual harmonicity from the univariate trace assumptions. -/
theorem harmonic : PDE.HarmonicAt V (a,w) := by
  refine ⟨_,_,_,_,directional T D a w 1 0 tr V hc hw hdata,
    directional T D a w Complex.I 0 tr V hc hw hdata,
    directional T D a w 0 1 tr V hc hw hdata,
    directional T D a w 0 Complex.I tr V hc hw hdata, ?_⟩
  obtain ⟨hx,hy,-⟩ := derivatives T D a w hw
  obtain ⟨hu,hv⟩ := uv T D a w hw
  let Z := pack D (da T 1 a w)
  let U := pack D (dw T 1 a w)
  have ha := pair tr (L T D a w) Z (Z†) hdata.cyc_a
  have hb := pair tr (L T D a w) U (U†) hdata.cyc_w
  have hsum : tr (L T D a w * lap T D a w) =
      tr (L T D a w * ((4:ℕ) • (Z† * L T D a w * Z))) +
      tr (L T D a w * ((4:ℕ) • (U† * L T D a w * U))) := by
    have he := Rectangular.laplacian_of_commutator T D a w hc hw
    dsimp only at he
    rw [← (inverse_eq T D a w hc hw).2] at he
    rw [he,smul_add,mul_add,map_add]
  simp only [lap,mul_add,map_add] at hsum
  simp only [coeff,map_sub,hx,hy,hu,hv]
  unfold Z U at *
  linarith only [ha,hb,hsum]

omit hw hdata

/-- Conditional form of the radial comparison. The Laplace equation,
the reflection, and the limiting minimum argument are all derived. -/
theorem determinant_two_radii {d : ℂ → ℝ → ℝ} {Λ M : ℝ}
    (hm : 0 ≤ M)
    (hone : ∀ z r, 0 < r → 1 ≤ d z r)
    (hgrowth : ∀ z r, 0 < r → r ≤ 1 → d z r ≤ 1 + Λ/r^2)
    (htrace : ∀ z r, 0 < r → Real.log (d z r) ≤ M / ((max (‖z‖ - ‖T‖) 0)^2 + r^2))
    (hcont : ContinuousOn (fun y : ℂ × ℝ => d y.1 y.2) {y | 0 < y.2})
    (hjac : ∀ z v, v ≠ 0 → Data T D z v tr (fun y => Real.log (d y.1 ‖y.2‖)))
    {r R : ℝ} (z : ℂ) (hr : 0 < r) (hrR : r ≤ R) :
    r^2 * d z r ≤ R^2 * d z R := by
  refine PDE.determinant_two_radii (norm_nonneg T) hm hone hgrowth htrace hcont ?_ z hr hrR
  rintro ⟨y,v⟩ hv
  have hv' : v ≠ 0 := norm_pos_iff.mp hv
  exact harmonic T D y v tr _ hc hv' (hjac y v hv')

end Hyponormal.Jacobi
