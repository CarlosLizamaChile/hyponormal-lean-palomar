module

public import Hyponormal.Compression
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Module

@[expose] public section

open scoped InnerProductSpace ComplexConjugate NNReal
open Set Metric ContinuousLinearMap
noncomputable section
namespace Hyponormal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

variable {ι : Type*} [Fintype ι] (E : Submodule ℂ H) [FiniteDimensional ℂ E] (b : OrthonormalBasis ι ℂ E)

/-! The positive trace bound, tested on arbitrary finite orthonormal
systems. No countable basis or separability assumption is needed. -/

def perpPart (v : H) : H := v - (E.orthogonalProjectionOnto v : H)

omit [CompleteSpace H] in
theorem decompose (v : H) :
    ‖v‖^2 = ‖perpPart E v‖^2 + ∑ i, ‖⟪(b i : H),v⟫_ℂ‖^2 := by
  have h := E.norm_sq_eq_add_norm_sq_starProjection v
  rw [Submodule.starProjection_orthogonal_val, add_comm, Submodule.starProjection_apply] at h
  unfold perpPart
  simp only [Submodule.norm_coe] at h
  rw [h, ← b.sum_sq_norm_inner_right]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi := (E.mem_orthogonal _).mp (E.sub_starProjection_mem_orthogonal v) (b i) (b i).property
  rw [inner_sub_right, Submodule.starProjection_apply, sub_eq_zero] at hi
  rw [Submodule.coe_inner, hi]

omit [CompleteSpace H] [FiniteDimensional ℂ E] in
theorem basis_orthonormal : Orthonormal ℂ (fun i => (b i : H)) :=
  ⟨b.orthonormal.1,b.orthonormal.2⟩

omit [CompleteSpace H] in
theorem perp_span (e v : H) (hv : v ∈ E ⊔ Submodule.span ℂ {e}) :
    ∃ c : ℂ, perpPart E v = c • perpPart E e := by
  obtain ⟨a,ha,u,hu,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hp : (E.orthogonalProjectionOnto a : H) = a :=
    (E.starProjection_eq_self_iff).mpr ha
  refine ⟨c,?_⟩
  unfold perpPart
  rw [map_add,map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, hp, smul_sub]
  abel

omit [CompleteSpace H] in
theorem perp_sq_mul (e v : H) (hv : v ∈ E ⊔ Submodule.span ℂ {e}) :
    ‖perpPart E e‖^2 * ‖perpPart E v‖^2 = ‖⟪perpPart E e,v⟫_ℂ‖^2 := by
  obtain ⟨c,hc⟩ := perp_span E e v hv
  have h := E.starProjection_inner_eq_zero e _ (E.orthogonalProjectionOnto v).property
  rw [Submodule.starProjection_apply] at h
  have hi : ⟪perpPart E e,v⟫_ℂ = ⟪perpPart E e,perpPart E v⟫_ℂ := by
    unfold perpPart
    rw [inner_sub_right,h,sub_zero]
  rw [hi,hc,inner_smul_right,inner_self_eq_norm_sq_to_K,norm_mul,norm_pow,
    RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),norm_smul]
  ring

theorem boundary_trace (T : Op) (e : H) (ht : ∀ x ∈ E, T x ∈ E ⊔ Submodule.span ℂ {e}) :
    ∑ i, ‖perpPart E (T (b i))‖^2 ≤ ‖T‖^2 := by
  by_cases he : perpPart E e = 0
  · have h (i : ι) : perpPart E (T (b i)) = 0 := by
      obtain ⟨c,hc⟩ := perp_span E _ _ (ht _ (b i).property)
      rw [hc,he,smul_zero]
    simp [h]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr he))
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, ‖⟪(b i : H),adjoint T (perpPart E e)⟫_ℂ‖^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [perp_sq_mul E _ _ (ht _ (b i).property), adjoint_inner_right, norm_inner_symm]
    _ ≤ ‖adjoint T (perpPart E e)‖^2 :=
      (basis_orthonormal E b).sum_inner_products_le _
    _ ≤ (‖adjoint T‖ * ‖perpPart E e‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((adjoint T).le_opNorm _) _
    _ = _ := by rw [adjoint.norm_map]; ring

theorem finite_trace (T : Op) (e : H) (ht : ∀ x ∈ E, T x ∈ E ⊔ Submodule.span ℂ {e}) :
    ∑ i, (‖T (b i)‖^2 - ‖adjoint T (b i)‖^2) ≤ ‖T‖^2 := by
  rw [Finset.sum_sub_distrib]
  have h : ∑ i, ‖T (b i)‖^2 =
      ∑ i, ‖perpPart E (T (b i))‖^2 + ∑ j, ∑ i, ‖⟪(b i : H),adjoint T (b j)⟫_ℂ‖^2 := by
    simp_rw [decompose E b (T _)]
    rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => ‖⟪(b j : H),T (b i)⟫_ℂ‖^2)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [adjoint_inner_right,norm_inner_symm]
  rw [h]
  have hB := Finset.sum_le_sum (s := Finset.univ) (fun (j : ι) _ =>
    (basis_orthonormal E b).sum_inner_products_le (s := Finset.univ) (adjoint T (b j)))
  linarith only [hB,boundary_trace E b T e ht]

open Filter Topology
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
/-- Any finite set of vectors can be simultaneously approximated by
projections onto finite-dimensional spaces with one boundary direction. -/
theorem approx_compressions {T : Op} (hc : RationallyCyclic T)
    (v : ι → H) :
    ∃ U : ℕ → Submodule ℂ H, ∃ _hU : ∀ n, FiniteDimensional ℂ (U n),
      (∀ n, ∃ e : H, ∀ x ∈ U n, T x ∈ U n ⊔ Submodule.span ℂ {e}) ∧
      ∀ i, Tendsto (fun n => ‖perpPart (U n) (v i)‖) atTop (𝓝 0) := by
  obtain ⟨s,hs,hf⟩ := rational_compression hc
  choose u hu hv using fun i => mem_closure_iff_seq_limit.mp (hs (v i))
  choose U e hU hmem hb using fun n => hf (Set.range (fun i => u i n))
    (Set.finite_range _) (by rintro _ ⟨i,rfl⟩; exact hu i n)
  refine ⟨U,hU,fun n => ⟨e n,hb n⟩,?_⟩
  intro i
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_norm_sub_tendsto_zero.mp (hv i)) (fun _ => norm_nonneg _) ?_
  intro n
  change ‖v i - ((U n).orthogonalProjectionOnto (v i) : H)‖ ≤ ‖u i n - v i‖
  rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_minimal, norm_sub_rev (u i n)]
  exact ciInf_le (show BddBelow (Set.range fun z : U n => ‖v i - (z : H)‖) from
    ⟨0, by rintro _ ⟨z,rfl⟩; exact norm_nonneg _⟩) ⟨u i n,hmem n ⟨i,rfl⟩⟩

theorem factor_estimate {T : Op} (hc : RationallyCyclic T)
    (D : K →L[ℂ] H)
    (hD : ∀ x : H, ‖adjoint D x‖^2 = ‖T x‖^2 - ‖adjoint T x‖^2)
    {v : ι → K} (hv : Orthonormal ℂ v) :
    ∑ i, ‖D (v i)‖^2 ≤ ‖T‖^2 := by
  obtain ⟨U,hU,hb,hl⟩ := approx_compressions hc (fun i => D (v i))
  have lim : Tendsto (fun n => ∑ i, (‖D (v i)‖^2 - ‖perpPart (U n) (D (v i))‖^2))
      atTop (𝓝 (∑ i, ‖D (v i)‖^2)) := by
    apply tendsto_finsetSum
    intro i _
    simpa using (tendsto_const_nhds (x := ‖D (v i)‖^2)).sub ((hl i).pow 2)
  apply le_of_tendsto' lim
  intro n
  let b' := stdOrthonormalBasis ℂ (U n)
  obtain ⟨e,he⟩ := hb n
  calc
    _ = ∑ j, ∑ i, ‖⟪v i, adjoint D (b' j)⟫_ℂ‖^2 := by
      rw [Finset.sum_comm (f := fun j i => ‖⟪v i, adjoint D (b' j)⟫_ℂ‖^2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [decompose (U n) b' (D (v i)),add_sub_cancel_left]
      apply Finset.sum_congr rfl
      intro j _
      rw [adjoint_inner_right,norm_inner_symm]
    _ ≤ ∑ j, ‖adjoint D (b' j)‖^2 :=
      Finset.sum_le_sum (fun j _ => hv.sum_inner_products_le _)
    _ ≤ ‖T‖^2 := by
      simp_rw [hD]
      exact finite_trace (U n) b' T e he

/-- The positive trace test on arbitrary finite orthonormal families,
given a Hilbert-space factorization of the self-commutator. -/
theorem trace_test {T : Op} (hc : RationallyCyclic T)
    (D : K →L[ℂ] H)
    (hD : ∀ x : H, ‖adjoint D x‖^2 = ‖T x‖^2 - ‖adjoint T x‖^2)
    {v : ι → H} (hv : Orthonormal ℂ v) :
    ∑ i, (‖T (v i)‖^2 - ‖adjoint T (v i)‖^2) ≤ ‖T‖^2 := by
  let U := Submodule.span ℂ (Set.range fun i => adjoint D (v i))
  let _ : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let b' := stdOrthonormalBasis ℂ U
  have hp (i : ι) : (U.orthogonalProjectionOnto (adjoint D (v i)) : K) = adjoint D (v i) :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i,rfl⟩)
  calc
    _ = ∑ j, ∑ i, ‖⟪v i, D (b' j)⟫_ℂ‖^2 := by
      rw [Finset.sum_comm (f := fun j i => ‖⟪v i, D (b' j)⟫_ℂ‖^2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hD, decompose U b' (adjoint D (v i)),perpPart,hp,sub_self,norm_zero,
        zero_pow (by decide : 2 ≠ 0),zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [← adjoint_inner_left D,norm_inner_symm]
    _ ≤ ∑ j, ‖D (b' j)‖^2 :=
      Finset.sum_le_sum (fun j _ => hv.sum_inner_products_le _)
    _ ≤ ‖T‖^2 := factor_estimate hc D hD (basis_orthonormal U b')

end Hyponormal
