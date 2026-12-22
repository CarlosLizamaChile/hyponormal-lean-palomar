module

public import Hyponormal.Major
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

open Filter Topology
noncomputable section
namespace Hyponormal.Wave

/-! # Scalar cosine approximation in the planar estimate

The first derivative of sine at zero gives the asymptotic defect of the
single cosine. A telescoping estimate for contractions transfers the
ordinary Euler limit to the powers, also at x = 0.
-/

theorem halfSum_cos (x t : ℝ) : halfSum x t = (Real.cos (t*x) : ℂ) := by
  rw [halfSum,Complex.ofReal_cos,Complex.cos,Complex.ofReal_mul,
      show -((t:ℂ)*Complex.I)*x = -((t:ℂ)*x)*Complex.I by ring,
      show ((t:ℂ)*Complex.I)*x = ((t:ℂ)*x)*Complex.I by ring]
  ring

theorem halfSum_bound (x t : ℝ) : ‖halfSum x t‖ ≤ 1 := by
  rw [halfSum_cos,Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

theorem halfSum_continuous (t : ℝ) : Continuous (fun x => halfSum x t) := by
  simp_rw [halfSum_cos]
  fun_prop

private lemma power_change {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) :
    |a^n - b^n| ≤ (n : ℝ) * |a-b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : |a^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
    calc
      _ = |a^n * (a-b) + (a^n-b^n) * b| := by rw [pow_succ,pow_succ]; ring_nf
      _ ≤ |a^n * (a-b)| + |(a^n-b^n) * b| := abs_add_le _ _
      _ = |a^n| * |a-b| + |a^n-b^n| * |b| := by rw [abs_mul,abs_mul]
      _ ≤ 1 * |a-b| + ((n:ℝ)*|a-b|)*1 := add_le_add
        (mul_le_mul_of_nonneg_right h (abs_nonneg _))
        (mul_le_mul ih hb (abs_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

private lemma scaled_defect (x v : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1) * (1 - Real.cos (Real.sqrt (2*v / ((n:ℝ)+1))*x)))
      atTop (𝓝 (v*x^2)) := by
  let t := fun n : ℕ => Real.sqrt (2*v / ((n:ℝ)+1))
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto t atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_const_nhds (x := 2*v)).div_atTop hn).sqrt
    · exact Eventually.of_forall (fun n => (show 0 < t n from by unfold t; positivity).ne')
  have hder : HasDerivAt (fun u : ℝ => Real.sin (u*x/2)) (x/2) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const x).div_const 2).sin
  have hs : Tendsto (fun u : ℝ => u⁻¹ * Real.sin (u*x/2)) (𝓝[≠] 0) (𝓝 (x/2)) := by
    simpa using hder.tendsto_slope_zero
  have h := ((hs.comp ht).pow 2).const_mul (4*v)
  rw [show 4*v*(x/2)^2 = v*x^2 by ring] at h
  apply h.congr'
  filter_upwards with n
  let y := t n*x/2
  have hcos : 1 - Real.cos (t n*x) = 2 * Real.sin y ^ 2 := by
    rw [show t n*x = 2*y by dsimp [y]; ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq y]
  have ht2 : t n^2 = 2*v/((n:ℝ)+1) := Real.sq_sqrt (by positivity)
  change 4*v*((t n)⁻¹ * Real.sin y)^2 = ((n:ℝ)+1)*(1-Real.cos (t n*x))
  rw [hcos,mul_pow,inv_pow,ht2]
  field_simp
  ring

private lemma cos_power_limit (x v : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => Real.cos (Real.sqrt (2*v / ((n:ℝ)+1))*x)^(n+1))
      atTop (𝓝 (Real.exp (-v*x^2))) := by
  let a (n : ℕ) := 1 + (-v*x^2)/((n:ℝ)+1)
  let b (n : ℕ) := Real.cos (Real.sqrt (2*v / ((n:ℝ)+1))*x)
  have ha : Tendsto (fun n : ℕ => a n^(n+1)) atTop (𝓝 (Real.exp (-v*x^2))) := by
    refine ((Real.tendsto_one_add_div_pow_exp (-v*x^2)).comp (tendsto_add_atTop_nat 1)).congr' ?_
    filter_upwards with n
    simp only [Function.comp_apply,a,Nat.cast_add,Nat.cast_one]
  have hz : Tendsto (fun n : ℕ => ((n:ℝ)+1)*|a n-b n|) atTop (𝓝 0) := by
    have h := ((scaled_defect x v hv).sub_const (v*x^2)).abs
    rw [sub_self, abs_zero] at h
    apply h.congr'
    filter_upwards with n
    conv_rhs => lhs; rw [← abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    rw [← abs_mul]
    congr 1
    unfold a b
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring
  apply ha.congr_dist
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hz
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (v*x^2))] with n hn
  have h₁ : 0 < (n:ℝ)+1 := by positivity
  have h₂ : -1 ≤ (-v*x^2)/((n:ℝ)+1) := by
    rw [le_div_iff₀ h₁]
    linarith
  have h₃ : (-v*x^2)/((n:ℝ)+1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) h₁.le
  have h₄ : |a n| ≤ 1 := abs_le.mpr (by unfold a; constructor <;> linarith)
  rw [Real.dist_eq]
  simpa only [Nat.cast_add,Nat.cast_one] using power_change h₄ (Real.abs_cos_le_one
    (Real.sqrt (2*v / ((n:ℝ)+1))*x)) (n+1)

/-- The scalar approximants converge pointwise to the heat multiplier. -/
theorem scalar_limit (x v : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => (halfSum x (Real.sqrt (2*v / ((n:ℝ)+1))))^(n+1))
      atTop (𝓝 ((Real.exp (-v*x^2) : ℝ) : ℂ)) := by
  simp_rw [halfSum_cos,← Complex.ofReal_pow]
  exact (Complex.continuous_ofReal.tendsto _).comp (cos_power_limit x v hv)

end Hyponormal.Wave
