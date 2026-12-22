module

public import Hyponormal.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section


/-! # From heat forms to the integrated resolvent bound of Lemma 3.2

Here the heat semigroup is the actual operator exponential of −B†B.
An explicit primitive avoids introducing a spectral measure for the passage
to the resolvent squared. No hyponormality is needed for this implication. -/
noncomputable section
open Filter Topology ContinuousLinearMap Set MeasureTheory
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.HeatSquare
open Correction
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable (B T : H →L[ℂ] H) (g v : H) (u : ℝ) {t : ℝ}

def semigroup (B : Op) (u : ℝ) : Op := NormedSpace.exp (u • (-(B† * B)))

def trajectory (B : Op) (g : H) (u : ℝ) := semigroup B u g

lemma zero : trajectory B g 0 = g := by
  rw [trajectory, semigroup, zero_smul, NormedSpace.exp_zero]
  rfl

lemma derivative :
    HasDerivAt (trajectory B g) (-((B†) (B (trajectory B g u)))) u := by
  have h : HasDerivAt (semigroup B) (-(B† * B) * semigroup B u) u :=
    hasDerivAt_exp_smul_const' (-(B† * B)) u
  have hv := ((ContinuousLinearMap.apply ℂ H g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u h
  change HasDerivAt (trajectory B g) ((-(B† * B) * semigroup B u) g) u at hv
  exact hv

lemma contraction (hu : 0 ≤ u) : ‖trajectory B g u‖ ≤ ‖g‖ := by
  have e (v : ℝ) : HasDerivAt (fun x => ‖trajectory B g x‖^2)
      (2 * (-‖B (trajectory B g v)‖^2)) v := by
    have h := (derivative B g v).norm_sq
    rw [inner_neg_right,real_inner_comm ((B†) _), adj_inner,
      real_inner_self_eq_norm_sq] at h
    exact h
  have ha := antitone_of_hasDerivAt_nonpos e
    (fun x => mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (sq_nonneg _)))
  have h := ha hu
  dsimp only at h
  rw [zero] at h
  exact le_of_sq_le_sq h (norm_nonneg _)

lemma semigroup_adj : (semigroup B u)† = semigroup B u := by
  have h : IsSelfAdjoint (u • (-(B† * B))) := by
    rw [isSelfAdjoint_iff,star_smul, star_trivial u, star_neg,star_mul,
      star_eq_adjoint,star_eq_adjoint,adjoint_adjoint]
  rw [← star_eq_adjoint]
  exact h.exp

lemma half_time : ⟪trajectory B g u,g⟫_ℝ = ‖trajectory B g (u/2)‖^2 := by
  let P := (u/2) • (-(B† * B))
  have hh : semigroup B u = semigroup B (u/2) * semigroup B (u/2) := by
    let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
    have he := NormedSpace.exp_add_of_commute (Commute.refl P)
    unfold P at he
    rw [← add_smul, add_halves] at he
    exact he
  rw [trajectory, hh]
  change ⟪semigroup B (u/2) (semigroup B (u/2) g),g⟫_ℝ = _
  rw [← semigroup_adj B (u/2), adj_inner, semigroup_adj,
    real_inner_self_eq_norm_sq]
  rfl

def weighted (B : Op) (g v : H) (t u : ℝ) :=
  Real.exp (-(t^2) * u) * ⟪trajectory B g u,v⟫_ℝ

lemma weighted_derivative (t : ℝ) :
    HasDerivAt (weighted B g v t) (-weighted B g (normalOp B t v) t u) u := by
  have e := ((hasDerivAt_id' u).const_mul (-(t^2))).exp
  have f := (derivative B g u).inner ℝ (hasDerivAt_const u v)
  rw [inner_zero_right, zero_add, inner_neg_left, adj_inner] at f
  convert e.mul f using 1
  · rfl
  rw [weighted,normalOp_apply,inner_add_right,real_inner_smul_right,
    real_inner_comm ((B†) _), adj_inner, real_inner_comm (B (trajectory B g u))]
  ring

def primitive (B : Op) (g : H) (ht : 0 < t) (u : ℝ) :=
  -(weighted B g (Correction.resolvent B ht (Correction.resolvent B ht g)) t u +
    u * weighted B g (Correction.resolvent B ht g) t u)

lemma primitive_derivative (ht : 0 < t) :
    HasDerivAt (primitive B g ht)
      (u * Real.exp (-(t^2) * u) * ⟪trajectory B g u,g⟫_ℝ) u := by
  let x := Correction.resolvent B ht g
  have ex := weighted_derivative B g (Correction.resolvent B ht x) u t
  have eg := weighted_derivative B g (Correction.resolvent B ht g) u t
  rw [normal_resolvent] at ex eg
  convert (ex.add ((hasDerivAt_id' u).mul eg)).neg using 1
  · rfl
  unfold x weighted
  ring

lemma weighted_decay (ht : 0 < t) (s : ℝ) :
    Tendsto (fun u : ℝ => u^s * weighted B g v t u) atTop (𝓝 0) := by
  have e := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s _ (sq_pos_of_pos ht)).mul_const
    (‖g‖ * ‖v‖)
  rw [zero_mul] at e
  refine squeeze_zero_norm' ?_ e
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [weighted, ← mul_assoc, norm_mul, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg hx _) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_left
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (contraction B g x hx) (norm_nonneg _)))
    (mul_nonneg (Real.rpow_nonneg hx _) (Real.exp_pos _).le)

lemma primitive_limit (ht : 0 < t) :
    Tendsto (primitive B g ht) atTop (𝓝 0) := by
  let x := Correction.resolvent B ht g
  have e := ((weighted_decay B g (Correction.resolvent B ht x) ht 0).add
    (weighted_decay B g x ht 1)).neg
  unfold primitive
  simpa only [Real.rpow_zero,one_mul, Real.rpow_one,zero_add,neg_zero,x] using e

lemma primitive_zero (ht : 0 < t) :
    primitive B g ht 0 = -‖Correction.resolvent B ht g‖^2 := by
  rw [primitive,zero_mul,add_zero,weighted,mul_zero,Real.exp_zero,one_mul,zero,
      ← resolvent_symm,real_inner_self_eq_norm_sq]

/-- Direct heat representation of the quadratic form of the squared resolvent.
It is an equality of convergent, ordinary Lebesgue integrals. -/
theorem laplace (ht : 0 < t) :
    ‖Correction.resolvent B ht g‖^2 =
    ∫ u : ℝ in Ioi 0, u * Real.exp (-(t^2)*u) * ⟪trajectory B g u,g⟫_ℝ := by
  have e := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x _ => primitive_derivative B g x ht) (fun x hx => by
      rw [half_time]
      exact mul_nonneg (mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) (sq_nonneg _))
    (primitive_limit B g ht)
  rw [primitive_zero,zero_sub,neg_neg] at e
  exact e.symm

def heat (T : Op) (g : H) (u : ℝ) (a : ℂ) : ℝ :=
  ⟪trajectory (A T a) g u,g⟫_ℝ

lemma heat_pos (a : ℂ) : 0 ≤ heat T g u a := by
  rw [heat,half_time]
  exact sq_nonneg _

omit [CompleteSpace H] in
lemma continuous_A : Continuous (A T) := by
  unfold A
  simp only [Algebra.algebraMap_eq_smul_one]
  exact (continuous_id.smul continuous_const).sub continuous_const

lemma heat_continuous : Continuous (Function.uncurry (heat T g)) := by
  have h : Continuous (fun p : ℝ × ℂ => A T p.2) := (continuous_A T).comp continuous_snd
  have h' : Continuous (fun p : ℝ × ℂ => (A T p.2)†) := adjoint.continuous.comp h
  have hv : Continuous (fun p : ℝ × ℂ => p.1 • (-((A T p.2)† * A T p.2))) :=
    continuous_fst.smul (h'.mul h).neg
  let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
  have he : Continuous (fun p : ℝ × ℂ => semigroup (A T p.2) p.1) :=
    NormedSpace.exp_continuous.comp hv
  exact (he.clm_apply continuous_const).inner continuous_const

open Gaussian

/-- The heat bound of (3.3), evaluated on the actual quadratic forms.
Integrability is explicit because Lean's integral of a
nonintegrable function is defined to be zero. -/
def HeatBound (T : Op) : Prop :=
  ∀ g u, 0 < u → Integrable (heat T g u) area ∧
    (∫ a, heat T g u a ∂area) ≤ ‖g‖^2 / u

/-- The first inequality of Lemma 3.2 implies the second one, including
all restrictions of the normalized plane measure. -/
theorem planar (ht : 0 < t) (hheat : HeatBound T) :
    Average.SquareBound area (A T) ht ∧
      ∀ E : Set ℂ, Average.SquareBound (area.restrict E) (A T) ht := by
  have : SFinite area := by unfold area; infer_instance
  have hm (g : H) : AEStronglyMeasurable (fun a => Correction.resolvent (A T a) ht g) area :=
    (((continuous_resolvent ht).comp (continuous_A T)).clm_apply continuous_const).aestronglyMeasurable
  have hb := Gaussian.square_bound (A T) ht (heat T) (fun x => (heat_continuous T x).measurable)
    (fun x v _ => heat_pos T x v) hheat hm (fun x a => laplace (A T a) x ht)
  exact ⟨hb, restrict_square_bound _ ht hb⟩

set_option maxHeartbeats 600000 in
/-- Only the ordered product representation of the heat form is
required here. No spectral measures are parameters. -/
theorem heat_of_product
    (data : ∀ g u, 0 < u → ProductData area (fun a => ‖a‖^2) (heat T g u) u ‖g‖) :
    HeatBound T := by
  intro x v hv
  have hm : Continuous (heat T x v) :=
    (heat_continuous T x).comp (f := fun a : ℂ => (v,a)) (continuous_const.prodMk continuous_id)
  exact heat_estimate (μ := area) (w := (fun a : ℂ => ‖a‖^2)) (m := ‖x‖) (k := heat T x v) hv (fun _ => sq_nonneg _) (fun _ h => area_weight h)
    hm.measurable (heat_pos T x v) (data x v hv)

theorem planar_of_product (ht : 0 < t)
    (data : ∀ g u, 0 < u → ProductData area (fun a => ‖a‖^2) (heat T g u) u ‖g‖) :
    Average.SquareBound area (A T) ht ∧
      ∀ E : Set ℂ, Average.SquareBound (area.restrict E) (A T) ht :=
  planar T ht (heat_of_product T data)
end Hyponormal.HeatSquare
