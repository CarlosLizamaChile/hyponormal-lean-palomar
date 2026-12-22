module

public import Hyponormal.Orbits

@[expose] public section

open scoped InnerProductSpace ComplexConjugate NNReal
open Set Metric ContinuousLinearMap
noncomputable section
namespace Hyponormal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

/-! Section 3, Lemma 3.1. The maximum principle is applied to a holomorphic
auxiliary map whose boundary values encode the adjoint, so no formal
integration of an antiholomorphic operator field is needed. -/

def A (T : Op) (z : ℂ) : Op := algebraMap ℂ (H →L[ℂ] H) z - T

omit [CompleteSpace H] in
theorem A_apply (T : Op) (z : ℂ) (x : H) : A T z x = z • x - T x := by
  simp [A, Algebra.algebraMap_eq_smul_one]

theorem A_adjoint_apply (T : Op) (z : ℂ) (x : H) :
    adjoint (A T z) x = conj z • x - adjoint T x := by
  unfold A
  rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smulₛₗ]
  have h1 : adjoint (1 : Op) = 1 := adjoint_id
  rw [h1, sub_apply, smul_apply, one_apply_eq_self]

omit [CompleteSpace H] in
theorem commute_A {S T : Op} (hs : Commute S T) (z : ℂ) :
    Commute S (A T z) :=
  (show Commute S (algebraMap ℂ (H →L[ℂ] H) z) from (Algebra.commutes z S).symm).sub_right hs

theorem shift_hyponormal {T : Op} (ht : IsHyponormal T) (z : ℂ) :
    IsHyponormal (A T z) := by
  intro x
  rw [A_adjoint_apply, A_apply]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (ht x) 2
  have h : ‖conj z • x - adjoint T x‖^2 ≤ ‖z • x - T x‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul,
      RCLike.norm_conj, inner_re_symm (𝕜 := ℂ) (z • x) (T x),
      inner_smul_left, inner_smul_right, adjoint_inner_right, starRingEnd_self_apply]
    exact add_le_add le_rfl hsq
  nlinarith [norm_nonneg (z • x - T x)]

omit [CompleteSpace H] in
theorem dense_range_shift {T : Op} (hd : Transitive T) (z : ℂ)
    (hn : A T z ≠ 0) : DenseRange (A T z) := by
  have hex : ∃ x : H, A T z x ≠ 0 := by
    by_contra! he
    apply hn
    ext x
    exact he x
  obtain ⟨x,hx⟩ := hex
  refine (hd _ hx).mono ?_
  rintro _ ⟨S,hS,rfl⟩
  exact ⟨S x, DFunLike.congr_fun (commute_A hS z).eq.symm x⟩

omit [CompleteSpace H] in
theorem injective_shift {T : Op} (hd : Transitive T) (z : ℂ)
    (hn : A T z ≠ 0) : Function.Injective (A T z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hnx
  apply hn
  have hsub : (orbit T x : Set H) ⊆ {y | A T z y = 0} := by
    rintro _ ⟨S,hS,rfl⟩
    change A T z (S x) = 0
    change (A T z * S) x = 0
    rw [← (commute_A hS z).eq, mul_apply_eq_comp, hx, map_zero]
  ext y
  exact closure_minimal hsub (isClosed_eq (A T z).continuous continuous_const) (hd x hnx y)

theorem local_bound {T : Op} (ht : IsHyponormal T) {z : ℂ} {x : H} {r : ℝ}
    (hr : 0 < r) {G : ℂ → H} (hg : DifferentiableOn ℂ G (closedBall z r))
    (he : ∀ w ∈ closedBall z r, A T w (G w) = x) :
    r * ‖G z‖ ≤ ‖x‖ := by
  let F : ℂ → H := fun w => (w-z) • adjoint (A T z) (G w) + ((r:ℂ)^2) • G w
  have hF : DifferentiableOn ℂ F (closedBall z r) :=
    ((differentiableOn_id.sub_const z).smul
      ((adjoint (A T z)).differentiable.comp_differentiableOn hg)).add
        (hg.const_smul ((r:ℂ)^2))
  have hC : ∀ w ∈ frontier (ball z r), ‖F w‖ ≤ r * ‖x‖ := by
    intro w hw
    rw [frontier_ball _ hr.ne', mem_sphere, dist_eq_norm] at hw
    have hm : (w-z) * conj (w-z) = (r:ℂ)^2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw, Complex.ofReal_pow]
    have hi : F w = (w-z) • adjoint (A T w) (G w) := by
      have hd : adjoint (A T w) (G w) = adjoint (A T z) (G w) + conj (w-z) • G w := by
        rw [A_adjoint_apply, A_adjoint_apply, map_sub, sub_smul]
        abel
      unfold F
      rw [hd, smul_add, smul_smul, hm]
    rw [hi, norm_smul, hw]
    apply mul_le_mul_of_nonneg_left _ hr.le
    have ht' := shift_hyponormal ht w (G w)
    rwa [he w (by rw [mem_closedBall, dist_eq_norm, hw])] at ht'
  rw [← closure_ball z hr.ne'] at hF
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hF.diffContOnCl hC (subset_closure (mem_ball_self hr))
  simp only [F, sub_self, zero_smul, zero_add, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at hb
  apply le_of_mul_le_mul_left _ hr
  nlinarith

theorem local_equation {T : Op} (ht : IsHyponormal T) (hd : Transitive T)
    {z : ℂ} (hz : z ∈ spectrum ℂ T) (hn : A T z ≠ 0) {x : H} {r : ℝ}
    (hr : 0 < r) {G : ℂ → H} (hg : DifferentiableOn ℂ G (closedBall z r))
    (he : ∀ w ∈ closedBall z r, A T w (G w) = x) : x = 0 := by
  by_contra hx
  have hsub : (orbit T x : Set H) ⊆ {y | r * ‖y‖ ≤ ‖A T z y‖} := by
    rintro _ ⟨S,hS,rfl⟩
    let B := A T z * S
    have hb : Commute B T :=
      ((commute_A (Commute.refl T) z).symm).mul_left hS
    have hp : ∀ w ∈ closedBall z r, A T w (B (G w)) = B x := by
      intro w hw
      change (A T w * B) (G w) = B x
      rw [← (commute_A hb w).eq, mul_apply_eq_comp, he w hw]
    have hbz : B (G z) = S x := by
      unfold B
      rw [← (commute_A hS z).eq, mul_apply_eq_comp, he z (mem_closedBall_self hr.le)]
    have h := local_bound ht hr (B.differentiable.comp_differentiableOn hg) hp
    rw [Function.comp_apply, hbz] at h
    exact h
  have hall : ∀ y : H, r * ‖y‖ ≤ ‖A T z y‖ := fun y =>
    closure_minimal hsub (isClosed_le (continuous_const.mul continuous_norm)
      (A T z).continuous.norm) (hd x hx y)
  have hal : AntilipschitzWith (⟨r⁻¹, by positivity⟩ : ℝ≥0) (A T z) := by
    apply ContinuousLinearMap.antilipschitz_of_bound
    intro y
    exact (le_inv_mul_iff₀ hr).mpr (hall y)
  have hclosed := hal.isClosed_range (A T z).uniformContinuous
  apply (spectrum.mem_iff.mp hz)
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  refine ⟨hal.injective, ?_⟩
  intro y
  have hy := dense_range_shift hd z hn y
  rw [hclosed.closure_eq] at hy
  exact hy

end Hyponormal
