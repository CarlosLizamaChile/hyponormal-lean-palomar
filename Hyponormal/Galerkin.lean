module

public import Hyponormal.Bounds
public import Hyponormal.Correction

@[expose] public section


/-! Strong convergence at the end of Lemma 2.2.
A net indexed by finite subsets avoids countable choices of coefficients.
The inverse is taken on E, then extended by zero on the perpendicular. -/
noncomputable section
open scoped InnerProductSpace
open ContinuousLinearMap Filter Topology
namespace Hyponormal.Galerkin
open Correction
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable (E : Submodule ℂ H) [FiniteDimensional ℂ E] {r : ℝ}

def cut (B : H →L[ℂ] H) (t : ℝ) : E →L[ℂ] E :=
  E.orthogonalProjectionOnto.comp ((normalOp B t).comp E.subtypeL)

lemma form (B : H →L[ℂ] H) (t : ℝ) (u : E) : t^2 * ‖u‖^2 ≤ ⟪cut E B t u,u⟫_ℝ := by
  have h := E.starProjection_inner_eq_zero (normalOp B t u) u u.property
  rw [inner_sub_left, Submodule.starProjection_apply, sub_eq_zero] at h
  rw [real_inner_eq_re_inner ℂ]
  change t^2 * ‖u‖^2 ≤ RCLike.re (⟪((E.orthogonalProjectionOnto (normalOp B t u)) : H), (u : H)⟫_ℂ)
  rw [← h, ← real_inner_eq_re_inner ℂ, normal_pair, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, Submodule.norm_coe]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma invertible (B : H →L[ℂ] H) (hr : 0 < r) : Function.Bijective (cut E B r) :=
  bijective_of_coercive _ (sq_pos_of_pos hr) (form E B r)

def cutEquiv (B : H →L[ℂ] H) (hr : 0 < r) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.ofBijective (cut E B r)
    (LinearMap.ker_eq_bot.mpr (invertible E B hr).1)
    (LinearMap.range_eq_top.mpr (invertible E B hr).2)

def R (B : H →L[ℂ] H) (hr : 0 < r) : Op :=
  E.subtypeL.comp ((cutEquiv E B hr).symm.toContinuousLinearMap.comp E.orthogonalProjectionOnto)

lemma left (B : H →L[ℂ] H) (hr : 0 < r) (u : E) : R E B hr (normalOp B r u) = u :=
  congrArg Subtype.val ((cutEquiv E B hr).symm_apply_apply u)

lemma uniform (B : H →L[ℂ] H) (hr : 0 < r) : ‖R E B hr‖ ≤ (r^2)⁻¹ := by
  refine opNorm_le_bound _ (by positivity) (fun x => ?_)
  let u := (cutEquiv E B hr).symm (E.orthogonalProjectionOnto x)
  change ‖(u : H)‖ ≤ _
  rw [Submodule.norm_coe, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hr)]
  by_cases hu : u = 0
  · rw [hu,norm_zero,zero_mul]; exact norm_nonneg _
  have he : cut E B r u = E.orthogonalProjectionOnto x :=
    (cutEquiv E B hr).apply_symm_apply _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hu)
  calc
    _ = r^2 * ‖u‖^2 := by ring
    _ ≤ ⟪cut E B r u,u⟫_ℝ := form E B r u
    _ ≤ ‖x‖ * ‖u‖ := by
      rw [he]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((E.orthogonalProjectionOnto.le_of_opNorm_le E.orthogonalProjectionOnto_norm_le x).trans
          (one_mul _).le) (norm_nonneg _))

lemma estimate (B : H →L[ℂ] H) (hr : 0 < r) (x : H) :
    ‖R E B hr x - resolvent B hr x‖ ≤
      ((r^2)⁻¹ * ‖normalOp B r‖ + 1) * ‖perpPart E (resolvent B hr x)‖ := by
  let y := resolvent B hr x
  let u := E.orthogonalProjectionOnto y
  have h : R E B hr (normalOp B r (perpPart E y)) = R E B hr x - (u : H) := by
    unfold perpPart
    rw [map_sub, map_sub, left, show normalOp B r y = x from normal_resolvent B hr x]
  calc
    _ ≤ ‖R E B hr x - (u : H)‖ + ‖(u : H) - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (r^2)⁻¹ * (‖normalOp B r‖ * ‖perpPart E y‖) + ‖perpPart E y‖ := by
      rw [← h, norm_sub_rev (u : H)]
      exact add_le_add ((R E B hr).le_of_opNorm_le (uniform E B hr) _ |>.trans
        (mul_le_mul_of_nonneg_left ((normalOp B r).le_opNorm _) (by positivity))) le_rfl
    _ = _ := by dsimp [y]; ring

/-- Split the limit problem into convergence on vectors and the trace-ideal step.
For the paper use B = (a I - T)*, so that B*B = Y. -/
theorem strong {J : Type*} {l : Filter J}
    (U : J → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (U i)]
    (hU : ∀ y, Tendsto (fun i => ‖perpPart (U i) y‖) l (𝓝 0))
    (B : Op) (hr : 0 < r) (x : H) :
    Tendsto (fun i => R (U i) B hr x) l (𝓝 (resolvent B hr x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => estimate (U i) B hr x) ?_
  simpa using (hU (resolvent B hr x)).const_mul ((r^2)⁻¹ * ‖normalOp B r‖ + 1)

/-- One net works for all points, radii, right hand sides, and finite bounds. -/
theorem simultaneous {T : Op} (hc : RationallyCyclic T) (ht : IsHyponormal T) :
    ∃ (s : Set H) (U : Finset s → Submodule ℂ H),
      ∃ _hU : ∀ i, FiniteDimensional ℂ (U i),
      (∀ i, ∃ e : H, ∀ x ∈ U i, T x ∈ U i ⊔ Submodule.span ℂ {e}) ∧
      (∀ y, Tendsto (fun i => ‖perpPart (U i) y‖) atTop (𝓝 0)) ∧
      (∀ z : ℂ, ∀ r : ℝ, ∀ hr : 0 < r, ∀ x : H,
        Tendsto (fun i => R (U i) (adjoint (A T z)) hr x) atTop
          (𝓝 (resolvent (adjoint (A T z)) hr x))) ∧
      ∀ z : ℂ, ∀ d : ℝ → ℝ,
        (∀ r : ℝ, 0 < r → Tendsto (fun i =>
          finiteRatio (U i) (stdOrthonormalBasis ℂ (U i)) T z r) atTop (𝓝 (d r))) →
        ∀ r t : ℝ, 0 < r → r ≤ t →
          1 ≤ d r ∧ d r ≤ 1 + ‖T‖^2/r^2 ∧ r^2 * d r ≤ t^2 * d t := by
  classical
  obtain ⟨s,hs,hfin⟩ := rational_compression hc
  choose U e hU hmem edge using fun i : Finset s =>
    hfin (Subtype.val '' (i : Set s)) (i.finite_toSet.image _)
      (by rintro _ ⟨w,_,rfl⟩; exact w.property)
  have hp (y : H) : Tendsto (fun i => ‖perpPart (U i) y‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨w,hw,hwy⟩ := Metric.mem_closure_iff.mp (hs y) ε hε
    let v : s := ⟨w,hw⟩
    filter_upwards [eventually_ge_atTop ({v} : Finset s)] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    change ‖y - ((U i).orthogonalProjectionOnto y : H)‖ < ε
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_minimal]
    have hw' : w ∈ U i := hmem i ⟨v,hi (Finset.mem_singleton_self v),rfl⟩
    rw [dist_eq_norm] at hwy
    exact lt_of_le_of_lt (ciInf_le (show BddBelow (Set.range fun z : U i => ‖y - (z : H)‖) from
      ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) ⟨w,hw'⟩) hwy
  exact ⟨s,U,hU,fun i => ⟨e i,edge i⟩,hp,
    fun z _ hr x => strong U hp (adjoint (A T z)) hr x,
    fun z d hd _ _ hr ht' => limits_of_ratios ht U (fun i => ⟨e i,edge i⟩) z d hd hr ht'⟩
end Hyponormal.Galerkin
