module

public import Hyponormal.Factor
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

@[expose] public section


/-! # The normal case

We use a spectral cutoff and convexity of orbit norms. This avoids the
need for a separate formalization of Fuglede's theorem. An affine function
g maps two spectral points to 0 and 2. A nonzero vector localized where
‖g‖ ≤ 1 has a bounded orbit under g(T), as does every commutant translate.
Convexity forces g(T) to be contractive on the closure of this orbit.
-/
open scoped InnerProductSpace ComplexConjugate
open Set ContinuousLinearMap
noncomputable section
namespace Hyponormal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

namespace NormalCase

lemma normal_hypo {B : Op} (hb : IsStarNormal B) : IsHyponormal B := by
  have hz : commutator B = 0 := by
    rw [commutator, ← star_eq_adjoint, sub_eq_zero]
    exact hb.star_comm_self.eq
  intro x
  have h := commutator_form B x
  rw [hz, zero_apply, inner_zero_left] at h
  have he := Complex.ofReal_eq_zero.mp h.symm
  exact le_of_sq_le_sq (by linarith only [he]) (norm_nonneg _)

lemma convex_norm {B : Op} (hb : IsHyponormal B) (x : H) :
    2 * ‖B x‖ ≤ ‖x‖ + ‖B (B x)‖ := by
  have h : ‖B x‖ ^ 2 ≤ ‖B (B x)‖ * ‖x‖ := by
    rw [apply_norm_sq_eq_inner_adjoint_left]
    exact (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb (B x)) (norm_nonneg x))
  nlinarith only [h, sq_nonneg (‖B (B x)‖ - ‖x‖), norm_nonneg (B (B x)),
    norm_nonneg x, norm_nonneg (B x)]

lemma convex_bounded {u : ℕ → ℝ} (h : ∀ n, 2 * u (n+1) ≤ u n + u (n+2))
    {C : ℝ} (hu : ∀ n, u n ≤ C) : u 1 ≤ u 0 := by
  let d := u 1 - u 0
  have hd : ∀ n, d ≤ u (n+1) - u n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => linarith only [ih, h n]
  have hj : ∀ n : ℕ, u 0 + n * d ≤ u n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul]
      linarith only [ih, hd n]
  by_contra! hc
  have hpos : 0 < d := sub_pos.mpr hc
  obtain ⟨n,hn⟩ := exists_nat_gt ((C - u 0) / d)
  linarith only [hj n, hu n, (div_lt_iff₀ hpos).mp hn]

theorem contraction {B : Op} (hb : IsHyponormal B) (x : H) {C : ℝ}
    (hx : ∀ n : ℕ, ‖(B ^ n) x‖ ≤ C) : ‖B x‖ ≤ ‖x‖ := by
  have hh : ∀ n : ℕ, 2 * ‖(B^(n+1)) x‖ ≤ ‖(B^n) x‖ + ‖(B^(n+2)) x‖ := by
    intro n
    rw [pow_succ' B (n+1), pow_succ' B n, mul_apply_eq_comp, mul_apply_eq_comp]
    exact convex_norm hb _
  simpa using convex_bounded (u := fun n => ‖(B^n) x‖) hh hx

theorem orbit_pair {T B F : Op} (hb : IsHyponormal B) (hn : 1 < ‖B‖)
    (hcom : ∀ S : Op, Commute S T → Commute S B)
    (hf : F ≠ 0) (hpow : ∀ n : ℕ, ‖B ^ n * F‖ ≤ 1) : PairExists T := by
  by_contra h
  obtain ⟨x,hx⟩ : ∃ x, F x ≠ 0 := by
    by_contra! he
    exact hf (ContinuousLinearMap.ext fun x => he x)
  have hd := transitive_of_no_pair h _ hx
  have hs : (orbit T (F x) : Set H) ⊆ {y | ‖B y‖ ≤ ‖y‖} := by
    rintro _ ⟨S,hS,rfl⟩
    apply contraction hb _ (C := ‖S‖ * ‖x‖)
    intro n
    rw [← mul_apply_eq_comp, ← ((hcom S hS).pow_right n).eq, mul_apply_eq_comp, ← mul_apply_eq_comp]
    apply le_trans (S.le_opNorm _)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg S)
    exact ((B^n * F).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hpow n))
  have hc : IsClosed {y : H | ‖B y‖ ≤ ‖y‖} :=
    isClosed_le B.continuous.norm continuous_norm
  apply (not_le.mpr hn)
  apply B.opNorm_le_bound zero_le_one
  intro y
  rw [one_mul]
  exact closure_minimal hs hc (hd y)


lemma localized_pair {T : Op} (ht : IsStarNormal T)
    (g : ℂ → ℂ) (hg : Continuous g)
    (hcom : ∀ S : Op, Commute S T → Commute S (cfc g T))
    {a b : ℂ} (ha : a ∈ spectrum ℂ T) (hb : b ∈ spectrum ℂ T)
    (hga : g a = 0) (hgb : 1 < ‖g b‖) : PairExists T := by
  let f : ℂ → ℂ := fun z => ↑(max (1 - ‖g z‖) 0)
  have hfc : Continuous f :=
    Complex.continuous_ofReal.comp ((continuous_const.sub hg.norm).max continuous_const)
  have hn : 1 < ‖cfc g T‖ := hgb.trans_le (norm_apply_le_norm_cfc g T hb hg.continuousOn ht)
  have hf : cfc f T ≠ 0 := by
    intro he
    have hh := norm_apply_le_norm_cfc f T ha hfc.continuousOn ht
    norm_num [he, f, hga] at hh
  apply orbit_pair (normal_hypo (cfc_predicate g T)) hn hcom hf
  intro n
  rw [← cfc_pow g n T hg.continuousOn ht,
    ← cfc_mul (fun z => g z ^ n) f T (hg.pow n).continuousOn hfc.continuousOn]
  apply norm_cfc_le zero_le_one
  intro z _
  change ‖g z ^ n * (↑(max (1 - ‖g z‖) 0) : ℂ)‖ ≤ 1
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
  rcases le_total ‖g z‖ 1 with hz | hz
  · exact (mul_le_of_le_one_left (le_max_right _ _) (pow_le_one₀ (norm_nonneg _) hz)).trans
      (max_le (sub_le_self _ (norm_nonneg _)) zero_le_one)
  · rw [max_eq_right (sub_nonpos.mpr hz), mul_zero]
    exact zero_le_one

end NormalCase

/-- A nonscalar bounded normal operator admits a nonzero orthogonal pair
for its entire commutant, without separability or a dimension hypothesis. -/
theorem normal_pair {T : Op} (ht : IsStarNormal T)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c) : PairExists T := by
  have : Nontrivial (H →L[ℂ] H) := ⟨T, _, hns 0⟩
  obtain ⟨a,ha⟩ := spectrum.nonempty T
  obtain ⟨b,hb,hne⟩ : ∃ b ∈ spectrum ℂ T, b ≠ a := by
    by_contra! h
    exact hns a (CFC.eq_algebraMap_of_spectrum_subset_singleton T a
      (fun z hz => h z hz) ht)
  let c : ℂ := 2 / (b - a)
  let g : ℂ → ℂ := fun z => c * (z - a)
  have hg : Continuous g := continuous_const.mul (continuous_id.sub continuous_const)
  have he : cfc g T = algebraMap ℂ (H →L[ℂ] H) c *
      (T - algebraMap ℂ (H →L[ℂ] H) a) := by
    unfold g
    rw [cfc_mul (fun _ : ℂ => c) (fun z => z-a) T continuousOn_const
      (continuous_id.sub continuous_const).continuousOn,
      cfc_sub (fun z : ℂ => z) (fun _ => a) T continuousOn_id continuousOn_const,
      cfc_const c T ht, cfc_const a T ht, cfc_id' ℂ T ht]
  apply NormalCase.localized_pair ht g hg _ ha hb (by simp [g])
  · have hg2 : g b = 2 := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    rw [hg2]
    norm_num
  · intro S hS
    rw [he]
    exact (show Commute S (algebraMap ℂ (H →L[ℂ] H) c) from (Algebra.commutes c S).symm).mul_right (hS.sub_right (Algebra.commutes a S).symm)

/-- Interface in terms of the self-commutator used in the manuscript. -/
theorem pair_of_commutator_zero {T : Op} (ht : commutator T = 0)
    (hns : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c) : PairExists T := by
  apply normal_pair _ hns
  rw [commutator, sub_eq_zero, ← star_eq_adjoint] at ht
  exact ⟨ht⟩


omit [CompleteSpace H] in
/-- A rational orbit of a scalar operator lies in a closed line. This also
covers the degenerate orbit of the zero vector. -/
theorem rational_nonscalar (hi : ¬ FiniteDimensional ℂ H) {T : Op}
    (hc : RationallyCyclic T) : ∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c := by
  intro c he
  subst T
  obtain ⟨v,hv⟩ := hc
  let M := Submodule.span ℂ ({v} : Set H)
  have hm : v ∈ M := Submodule.subset_span (Set.mem_singleton v)
  have ha (p : Polynomial ℂ) (x : H) :
      Polynomial.aeval (algebraMap ℂ (H →L[ℂ] H) c) p x = p.eval c • x := by
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
  have hd : Dense (M : Set H) := by
    apply hv.mono
    rintro _ ⟨p,q,B,_,hr,rfl⟩
    have hq : q.eval c • B v = v := by rw [← ha, ← mul_apply_eq_comp, hr, one_apply_eq_self]
    rw [ha]
    apply M.smul_mem
    by_cases hz : q.eval c = 0
    · rw [hz, zero_smul] at hq
      rw [← hq, map_zero]
      exact M.zero_mem
    · have hx := M.smul_mem (q.eval c)⁻¹ hm
      rwa [← hq, inv_smul_smul₀ hz] at hx
  apply hi
  apply FiniteDimensional.of_surjective M.subtype
  intro x
  exact ⟨⟨x, closure_minimal Set.Subset.rfl M.isClosed_of_finiteDimensional (hd x)⟩,rfl⟩

theorem normal_rational_pair (hi : ¬ FiniteDimensional ℂ H) {T : Op}
    (hc : RationallyCyclic T) (ht : commutator T = 0) : PairExists T :=
  pair_of_commutator_zero ht (rational_nonscalar hi hc)

end Hyponormal
