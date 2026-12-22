module

public import Hyponormal.Local
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

@[expose] public section


/-! # Spectral preliminaries in §3

Hyponormality implies logarithmic convexity of every norm orbit. The argument
never divides by a term of the orbit without excluding zero. Gelfand's
formula then implies the existence of two distinct spectral points for any
nonscalar hyponormal operator, without a separability hypothesis.
-/

noncomputable section
open Filter ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ENNReal NNReal Topology
namespace Hyponormal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H}

namespace IsHyponormal

/-- The elementary inequality used in §3. -/
theorem log_convex (ht : IsHyponormal T) (x : H) :
    ‖T x‖ ^ 2 ≤ ‖T (T x)‖ * ‖x‖ := by
  calc
    _ = ‖⟪(T†) (T x),x⟫_ℂ‖ := by
      rw [adjoint_inner_left, inner_self_eq_norm_sq_to_K, norm_pow,
        RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖(T†) (T x)‖ * ‖x‖ := norm_inner_le_norm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (ht (T x)) (norm_nonneg _)

/-- Cross-multiplied lower bound on successive ratios, valid even at zero. -/
theorem orbit_ratio (ht : IsHyponormal T) (x : H) (n : ℕ) :
    ‖T x‖ * ‖(T^n) x‖ ≤ ‖x‖ * ‖(T^(n+1)) x‖ := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have hl : ‖(T^(n+1)) x‖^2 ≤ ‖(T^(n+1+1)) x‖ * ‖(T^n) x‖ := by
      simpa only [pow_succ' T (n+1),pow_succ' T n,mul_apply_eq_comp] using ht.log_convex ((T^n) x)
    rcases (norm_nonneg ((T^n) x)).eq_or_lt with h0 | hp
    · rw [← h0,mul_zero] at hl
      have hz : ‖(T^(n+1)) x‖ = 0 := by nlinarith
      rw [hz,mul_zero]
      positivity
    · apply le_of_mul_le_mul_right _ hp
      linarith only [mul_le_mul_of_nonneg_right ih (norm_nonneg ((T^(n+1)) x)),
        mul_le_mul_of_nonneg_left hl (norm_nonneg x)]

theorem orbit_power (ht : IsHyponormal T) (x : H) (n : ℕ) :
    ‖T x‖^n * ‖x‖ ≤ ‖x‖^n * ‖(T^n) x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ ‖T x‖, pow_succ ‖x‖]
    linarith only [mul_le_mul_of_nonneg_left ih (norm_nonneg (T x)),
      mul_le_mul_of_nonneg_left (ht.orbit_ratio x n) (pow_nonneg (norm_nonneg x) n)]

theorem unit_power (ht : IsHyponormal T) {x : H} (hx : ‖x‖ = 1) (n : ℕ) :
    ‖T x‖^n ≤ ‖(T^n) x‖ := by
  simpa only [hx,one_pow,one_mul,mul_one] using ht.orbit_power x n

variable [Nontrivial H]

/-- All powers have maximal operator norm. -/
theorem norm_power (ht : IsHyponormal T) (n : ℕ) : ‖T^n‖ = ‖T‖^n := by
  by_cases hn : n = 0
  · simp [hn]
  refine le_antisymm (norm_pow_le _ _) ?_
  have h : ‖T‖ ≤ ‖T^n‖ ^ (n⁻¹ : ℝ) := by
    apply T.opNorm_le_bound (by positivity)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hx' := norm_pos_iff.mpr hx
    have hp : (‖T x‖ / ‖x‖)^n ≤ ‖T^n‖ := by
      rw [div_pow,div_le_iff₀ (pow_pos hx' n)]
      apply le_of_mul_le_mul_right _ hx'
      refine (ht.orbit_power x n).trans ?_
      exact (mul_le_mul_of_nonneg_left ((T^n).le_opNorm x)
        (pow_nonneg (norm_nonneg x) n)).trans_eq (by ring)
    have hroot := Real.rpow_le_rpow (by positivity) hp (by positivity : 0 ≤ (n⁻¹ : ℝ))
    rw [Real.pow_rpow_inv_natCast (by positivity) hn, div_le_iff₀ hx'] at hroot
    exact hroot
  have h' := pow_le_pow_left₀ (norm_nonneg _) h n
  rwa [Real.rpow_inv_natCast_pow (norm_nonneg _) hn] at h'

/-- Gelfand's formula applied to the exact power norms. -/
theorem radius_eq_norm (ht : IsHyponormal T) :
    spectralRadius ℂ T = (‖T‖₊ : ℝ≥0∞) := by
  have hp := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have he : (fun n : ℕ => ENNReal.ofReal (‖T^n‖ ^ (1 / n : ℝ))) =ᶠ[atTop]
      (fun _ : ℕ => (‖T‖₊ : ℝ≥0∞)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ht.norm_power, one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) hn.ne']
    simp; rfl
  exact tendsto_nhds_unique (hp.congr' he) tendsto_const_nhds

/-- Every translate has a farthest spectral point at its operator norm. -/
theorem furthest (ht : IsHyponormal T) (a : ℂ) :
    ∃ b ∈ spectrum ℂ T, ‖a-b‖ = ‖A T a‖ := by
  obtain ⟨z,hz,he⟩ := spectrum.exists_eNorm_eq_spectralRadius (A T a)
  change (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ (A T a) at he
  rw [(shift_hyponormal ht a).radius_eq_norm, ENNReal.coe_inj] at he
  refine ⟨a-z,?_,?_⟩
  · rw [spectrum.mem_iff] at hz ⊢
    rw [map_sub, show algebraMap ℂ (H →L[ℂ] H) a - algebraMap ℂ (H →L[ℂ] H) z - T =
      -(algebraMap ℂ (H →L[ℂ] H) z - A T a) by unfold A; abel, IsUnit.neg_iff]
    exact hz
  · rw [sub_sub_cancel]
    exact congrArg (fun t : ℝ≥0 => (t : ℝ)) he

theorem two_spectral_points (ht : IsHyponormal T) (hT : ∀ a : ℂ, A T a ≠ 0) :
    ∃ a ∈ spectrum ℂ T, ∃ b ∈ spectrum ℂ T, a ≠ b := by
  obtain ⟨a,ha⟩ := spectrum.nonempty T
  obtain ⟨b,hb,he⟩ := ht.furthest a
  refine ⟨a,ha,b,hb,?_⟩
  intro hab
  exact (hT a) (norm_eq_zero.mp (by rw [← he,hab,sub_self,norm_zero]))

theorem spectrum_not_subsingleton (ht : IsHyponormal T)
    (hT : ∀ a : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) a) :
    ¬ (spectrum ℂ T).Subsingleton := by
  obtain ⟨a,ha,b,hb,hne⟩ := ht.two_spectral_points (fun z h => hT z (sub_eq_zero.mp h).symm)
  exact fun hs => hne (hs ha hb)

end IsHyponormal
end Hyponormal
