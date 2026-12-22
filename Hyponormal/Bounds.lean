module

public import Hyponormal.Finite
public import Hyponormal.Factor
public import Hyponormal.Local

@[expose] public section

open scoped InnerProductSpace ComplexConjugate NNReal
open Set Metric ContinuousLinearMap
noncomputable section
namespace Hyponormal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

open Filter Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Submodule ℂ H)
  [FiniteDimensional ℂ E] (b : OrthonormalBasis ι ℂ E)

omit [CompleteSpace H] [DecidableEq ι] in
theorem residual_is_perp (F : ι → H) (i : ι) :
    Finite.residual (fun j => (b j : H)) F i = perpPart E (F i) := by
  have he := congrArg E.subtype (b.sum_repr' (E.orthogonalProjectionOnto (F i)))
  rw [map_sum] at he
  unfold Finite.residual perpPart
  congr 1
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  have hh := (E.mem_orthogonal _).mp (E.sub_starProjection_mem_orthogonal (F i))
    (b j) (b j).property
  rw [inner_sub_right, sub_eq_zero] at hh
  rw [map_smul,Submodule.coe_inner]
  change ⟪(b j:H),F i⟫_ℂ • (b j:H) = _
  rw [hh]
  rfl

def finiteRatio (T : Op) (z : ℂ) (r : ℝ) :=
  Finite.ratio (Finite.gramMat (fun i => A T z (b i)))
    (Finite.gramMat (fun i => adjoint (A T z) (b i))) r

omit [CompleteSpace H] in
theorem shift_perp (T : Op) (z : ℂ) (u : E) :
    perpPart E (A T z u) = -perpPart E (T u) := by
  unfold perpPart
  rw [A_apply, map_sub, map_smul, E.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.coe_sub, Submodule.coe_smul_of_tower]
  abel

theorem finite_bounds (T : Op) (ht : IsHyponormal T) (e : H)
    (hE : ∀ x ∈ E, T x ∈ E ⊔ Submodule.span ℂ {e})
    (z : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    1 ≤ finiteRatio E b T z r ∧ finiteRatio E b T z r ≤ 1 + ‖T‖^2/r^2 ∧
      r^2 * finiteRatio E b T z r ≤ R^2 * finiteRatio E b T z R := by
  obtain ⟨D,hD,_⟩ := commutator_factor (shift_hyponormal ht z)
  have hg (x y : H) : ⟪A T z x,A T z y⟫_ℂ - ⟪adjoint (A T z) x,adjoint (A T z) y⟫_ℂ =
      ⟪adjoint D x,adjoint D y⟫_ℂ := by
    have h := congrArg (fun U : Op => ⟪U x,y⟫_ℂ) hD
    change ⟪commutator (A T z) x,y⟫_ℂ = ⟪D (adjoint D x),y⟫_ℂ at h
    rw [commutator,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_left,
      adjoint_inner_left,← adjoint_inner_right (A T z) (adjoint (A T z) x) y,
      ← adjoint_inner_right D] at h
    exact h
  refine Finite.orthonormal_compression_bounds (basis_orthonormal E b)
    (fun i => A T z (b i)) (fun i => adjoint (A T z) (b i)) (fun i => adjoint D (b i))
    (fun i j => adjoint_inner_right _ _ _) (fun i j => hg _ _) (perpPart E e) ?_ hr hrR ?_
  · intro i
    obtain ⟨c,hc⟩ := perp_span E _ _ (hE _ (b i).property)
    exact ⟨-c,by rw [residual_is_perp,shift_perp,hc,neg_smul]⟩
  · simp_rw [residual_is_perp,shift_perp,norm_neg]
    exact boundary_trace E b T e hE

/-- No Fredholm determinant is asserted. For any family of compressions
as above, any pointwise limit of the finite determinant ratios inherits
both inequalities. -/
theorem limits_of_ratios {J : Type*} {l : Filter J} [l.NeBot] {T : Op} (ht : IsHyponormal T)
    (U : J → Submodule ℂ H) [∀ j, FiniteDimensional ℂ (U j)]
    (edge : ∀ j, ∃ e : H, ∀ x ∈ U j, T x ∈ U j ⊔ Submodule.span ℂ {e})
    (z : ℂ) (d : ℝ → ℝ)
    (lim : ∀ r : ℝ, 0 < r → Tendsto (fun j =>
      finiteRatio (U j) (stdOrthonormalBasis ℂ (U j)) T z r) l (𝓝 (d r)))
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    1 ≤ d r ∧ d r ≤ 1 + ‖T‖^2/r^2 ∧ r^2 * d r ≤ R^2 * d R := by
  have h (j : J) := finite_bounds (U j) (stdOrthonormalBasis ℂ (U j)) T ht
    (edge j).choose (edge j).choose_spec z hr hrR
  exact ⟨ge_of_tendsto' (lim r hr) (fun j => (h j).1),
    le_of_tendsto' (lim r hr) (fun j => (h j).2.1),
    le_of_tendsto_of_tendsto' ((lim r hr).const_mul _) ((lim R (hr.trans_le hrR)).const_mul _)
      (fun j => (h j).2.2)⟩
end Hyponormal
