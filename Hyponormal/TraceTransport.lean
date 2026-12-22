module

public import Hyponormal.Jacobi

@[expose] public section


/-! Derivative under the trace from boundedness of the fixed sandwich.
The trace on the full bounded-operator space need not be continuous. -/
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate InnerProduct
namespace Hyponormal.Jacobi
open Correction ResolventDerivatives Rectangular Determinant.Reflection
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "Op" => (H →L[ℂ] H)
local notation "Out" => (K →L[ℂ] K)
variable (T : H →L[ℂ] H) (D : K →L[ℂ] H) (a w h k : ℂ)

lemma transport_aux {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : X →L[ℝ] Y) (tr : Y →+ ℝ) (τ : X →L[ℝ] ℝ)
    (e : ∀ x, tr (P x) = τ x)
    {f : ℝ → X} {g : ℝ → Y} {B : Y}
    (hf : DifferentiableAt ℝ f 0)
    (he : g =ᶠ[𝓝 0] P ∘ f) (hg : HasDerivAt g B 0) :
    HasDerivAt (fun t => tr (g t)) (tr B) 0 := by
  have hp := (P.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt).congr_of_eventuallyEq he
  rw [hg.unique hp,e]
  apply (τ.hasFDerivAt.comp_hasDerivAt 0 hf.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  exact (congrArg tr ht).trans (e (f t))

lemma prod (X Y : Op) :
    (1 - pack D X) * pack D Y = pack D ((1 - X * D.comp (D†)) * Y) := by
  ext x
  simp only [mul_apply_eq_comp,sub_apply,one_apply_eq_self,pack_apply,comp_apply,map_sub]

def ra (T : Op) (a w h k : ℂ) (t : ℝ) := R T (a + t • h) (w + t • k)
def ga (T : Op) (D : K →L[ℂ] H) (a w h k : ℂ) (t : ℝ) :=
  Ring.inverse (Q T (a + t • h) (w + t • k) + D.comp (D†))

def factor (T : Op) (D : K →L[ℂ] H) (a w h k : ℂ) (t : ℝ) :=
  (1 - ga T D a w h k t * D.comp (D†)) * deriv (ra T a w h k) t

variable (hc : commutator T = D.comp (D†))
include hc

lemma normalQ :
    Q T a w + D.comp (D†) = normalOp (A T a) ‖w‖ := by
  have he := Rectangular.translated_defect T D a hc
  rw [Q,add_right_comm,← he]
  rfl

lemma inv_factor (hw : w ≠ 0) :
    Ring.inverse (family T D a w) =
    1 - pack D (Ring.inverse (Q T a w + D.comp (D†))) := by
  change L T D a w = _
  rw [(inverse_eq T D a w hc hw).2, normalQ T D a w hc]
  have h : Ring.inverse (normalOp (A T a) ‖w‖) =
      Correction.resolvent (A T a) (norm_pos_iff.mpr hw) :=
        Ring.inverse_unit (normalUnit (A T a) (norm_pos_iff.mpr hw))
  rw [h]
  rfl

variable (hw : w ≠ 0)
include hw

lemma smooth_factor :
    DifferentiableAt ℝ (factor T D a w h k) 0 := by
  have hu : IsUnit (Q T (a + (0:ℝ) • h) (w + (0:ℝ) • k)) := by
    simpa using unit T a w hw
  have hu' : IsUnit (Q T (a + (0:ℝ) • h) (w + (0:ℝ) • k) + D.comp (D†)) := by
    simp only [zero_smul,add_zero,normalQ T D a w hc]
    exact (normalUnit (A T a) (norm_pos_iff.mpr hw)).isUnit
  have h' : HasDerivAt (fun t : ℝ => V T a w h k + t • W (H := H) h k) (W h k) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (W (H := H) h k)).const_add (V T a w h k))
  have hf : DifferentiableAt ℝ (deriv (ra T a w h k)) 0 :=
    (inverse_second (Q_deriv T a w h k) h' hu).differentiableAt
  have hg : DifferentiableAt ℝ (ga T D a w h k) 0 :=
    (inverse_deriv ((Q_deriv T a w h k 0).add_const (D.comp (D†))) hu').differentiableAt
  exact (differentiableAt_const (1:Op) |>.sub (hg.mul_const (D.comp (D†)))).mul hf

lemma current_factored :
    current (path T D a w h k) =ᶠ[𝓝 0]
      ((pack D).restrictScalars ℝ) ∘ factor T D a w h k := by
  have hne : ∀ᶠ t : ℝ in 𝓝 0, w + t • k ≠ 0 := by
    have c : Continuous (fun t : ℝ => w + t • k) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact c.continuousAt.eventually_ne (by simpa using hw)
  filter_upwards [hne] with t ht
  have e := inverse_deriv (Q_deriv T a w h k t) (unit T _ _ ht)
  have h1 : HasDerivAt (ra T a w h k) (deriv (ra T a w h k) t) t :=
    e.differentiableAt.hasDerivAt
  have ee : deriv (path T D a w h k) t = pack D (deriv (ra T a w h k) t) :=
    (((pack D).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h1).const_add 1 |>.deriv
  rw [current,ee,path,inv_factor T D _ _ hc ht, prod]
  rfl

/-- The derivative commutes with the trace provided only that
B ↦ tr(D† B D) is continuous linear on all bounded operators B. -/
theorem trace_transport (tr : Out →+ ℝ) (τ : Op →L[ℝ] ℝ)
    (e : ∀ x, tr (pack D x) = τ x) (B : Out)
    (hg : HasDerivAt (current (path T D a w h k)) B 0) :
    HasDerivAt (fun t => tr (current (path T D a w h k) t)) (tr B) 0 :=
  transport_aux ((pack D).restrictScalars ℝ) tr τ e
    (smooth_factor T D a w h k hc hw)
    (current_factored T D a w h k hc hw) hg

/-- A directly usable version requiring the first-order Jacobi formula,
boundedness of a fixed sandwich and cyclicity on two products. -/
theorem harmonic_of_trace (tr : Out →+ ℝ) (τ : Op →L[ℝ] ℝ)
    (e : ∀ x, tr (pack D x) = τ x)
    (v : PDE.P → ℝ)
    (jac : ∀ h k : ℂ, ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (v ∘ PDE.line (a,w) (h,k)) (tr (current (path T D a w h k) t)) t)
    (ha : let Z := pack D (da T 1 a w)
          Cycle tr (L T D a w) Z (Z†))
    (hu : let U := pack D (dw T 1 a w)
          Cycle tr (L T D a w) U (U†)) :
    PDE.HarmonicAt v (a,w) :=
  harmonic T D a w tr v hc hw
    ⟨jac, fun x y => trace_transport T D a w x y hc hw tr τ e, ha, hu⟩
end Hyponormal.Jacobi
