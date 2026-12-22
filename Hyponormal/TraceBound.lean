module

public import Hyponormal.Frames
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section


noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.Frames
open FormDet
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! # Positive trace bounds and Hilbert–Schmidt operators

The finite-family trace test is equivalent to summability on any one
Hilbert basis, even when that basis is uncountable. The operator below
is factored as DD†, so all diagonal entries are nonnegative.
-/

def PositiveTraceBound (C : H →L[ℂ] H) (L : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → H), Orthonormal ℂ f →
    ∑ i, (⟪f i, C (f i)⟫_ℂ).re ≤ L

variable (D : K →L[ℂ] H) {L : ℝ}

/-- The finite-family Hilbert–Schmidt bound is inherited by the adjoint. -/
theorem hs_adjoint (h : HSBdd D L) : HSBdd (adjoint D) L := by
  intro ι _ v hv
  let U := Submodule.span ℂ (Set.range fun i => adjoint D (v i))
  let : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let b := stdOrthonormalBasis ℂ U
  have hp (i : ι) : (U.orthogonalProjectionOnto (adjoint D (v i)) : K) = adjoint D (v i) :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span ⟨i,rfl⟩)
  calc
    _ = ∑ j, ∑ i, ‖⟪v i, D (b j)⟫_ℂ‖^2 := by
      rw [Finset.sum_comm (f := fun j i => ‖⟪v i, D (b j)⟫_ℂ‖^2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [decompose U b (adjoint D (v i)),perpPart,hp,sub_self,norm_zero,
        zero_pow (by decide : 2 ≠ 0),zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [← adjoint_inner_left D,norm_inner_symm]
    _ ≤ ∑ j, ‖D (b j)‖^2 :=
      Finset.sum_le_sum (fun j _ => hv.sum_inner_products_le _)
    _ ≤ L := h _ (basis_orthonormal U b)

lemma diag_D (x : H) :
    (⟪x,D.comp (adjoint D) x⟫_ℂ).re = ‖adjoint D x‖^2 := by
  rw [comp_apply,←adjoint_inner_left D]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (adjoint D x)

theorem trace_iff_hs_adjoint :
    PositiveTraceBound (D.comp (adjoint D)) L ↔ HSBdd (adjoint D) L := by
  simp only [PositiveTraceBound,HSBdd,diag_D]

theorem hs_of_trace (h : PositiveTraceBound (D.comp (adjoint D)) L) : HSBdd D L := by
  have hh : HSBdd (adjoint (adjoint D)) L :=
    hs_adjoint (adjoint D) ((trace_iff_hs_adjoint D).mp h)
  rwa [adjoint_adjoint] at hh

theorem trace_iff_hs :
    PositiveTraceBound (D.comp (adjoint D)) L ↔ HSBdd D L :=
  ⟨hs_of_trace D,fun h => (trace_iff_hs_adjoint D).mpr (hs_adjoint D h)⟩


variable {α : Type*}

omit [CompleteSpace K] [CompleteSpace H] in
lemma hs_finset (h : HSBdd D L) (b : α → K) (hb : Orthonormal ℂ b) (s : Finset α) :
    ∑ j ∈ s, ‖D (b j)‖ ^ 2 ≤ L := by
  let e := (Fintype.equivFin ↥s).symm
  let i : Fin (Fintype.card ↥s) → α := fun j => (e j).val
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  rw [← Finset.sum_attach s (fun j => ‖D (b j)‖ ^ 2)]
  refine le_trans (le_of_eq ?_) (h _ (hb.comp i hi))
  exact (Fintype.sum_equiv e _ (fun j => ‖D (b j.val)‖ ^ 2) (fun _ => rfl)).symm

omit [CompleteSpace K] in
lemma parseval (b : HilbertBasis α ℂ K) (x : K) :
    HasSum (fun j => ‖⟪x,b j⟫_ℂ‖ ^ 2) (‖x‖^2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  have hn (j : α) : (⟪x,b j⟫_ℂ * ⟪b j,x⟫_ℂ).re = ‖⟪x,b j⟫_ℂ‖^2 := by
    rw [← inner_conj_symm (b j) x,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp_rw [hn] at h
  rw [show (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x] at h
  exact h

theorem hs_iff_basis (b : HilbertBasis α ℂ K) :
    HSBdd D L ↔ Summable (fun j => ‖D (b j)‖^2) ∧ ∑' j, ‖D (b j)‖^2 ≤ L := by
  constructor
  · intro h
    have hf := hs_finset D h b b.orthonormal
    have hs : Summable (fun j => ‖D (b j)‖^2) :=
      summable_of_sum_le (fun _ => sq_nonneg _) hf
    exact ⟨hs,hs.tsum_le_of_sum_le hf⟩
  · rintro ⟨hs,hl⟩
    have hadj : HSBdd (adjoint D) L := by
      intro ι _ v hv
      have hsum (i : ι) : HasSum (fun j => ‖⟪v i,D (b j)⟫_ℂ‖^2) (‖adjoint D (v i)‖^2) := by
        simp_rw [←adjoint_inner_left D]
        exact parseval b _
      refine le_trans ?_ hl
      have ha := hasSum_sum (s := Finset.univ) (fun i _ => hsum i)
      exact hasSum_le (fun j => hv.sum_inner_products_le (D (b j))) ha hs.hasSum
    intro ι _ v hv
    exact hs_of_trace D (L := L) ((trace_iff_hs_adjoint D (L := L)).mpr hadj) v hv

theorem trace_iff_basis (b : HilbertBasis α ℂ H) :
    PositiveTraceBound (D.comp (adjoint D)) L ↔
    Summable (fun j => (⟪b j,D.comp (adjoint D) (b j)⟫_ℂ).re) ∧
      ∑' j, (⟪b j,D.comp (adjoint D) (b j)⟫_ℂ).re ≤ L := by
  simp only [trace_iff_hs_adjoint,diag_D,hs_iff_basis (adjoint D) b]

/-- The positive trace test, stated directly using an arbitrary Hilbert
basis. No countability restriction on the index set is imposed. -/
theorem positive_trace_iff_basis {C : H →L[ℂ] H} (hC : C.IsPositive) (b : HilbertBasis α ℂ H) :
    PositiveTraceBound C L ↔
    Summable (fun j => (⟪b j,C (b j)⟫_ℂ).re) ∧ ∑' j, (⟪b j,C (b j)⟫_ℂ).re ≤ L := by
  obtain ⟨A,hA,_,hA2⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hC.isSelfAdjoint hC.spectrumRestricts
  have he : C = A.comp (adjoint A) := by
    change C = A * adjoint A
    rw [←star_eq_adjoint,hA.star_eq,hA2]
  rw [he]
  exact trace_iff_basis A b

theorem trace_class_iff_summable {C : H →L[ℂ] H} (hC : C.IsPositive)
    (b : HilbertBasis α ℂ H) :
    (∃ L, PositiveTraceBound C L) ↔ Summable (fun j => (⟪b j,C (b j)⟫_ℂ).re) := by
  constructor
  · rintro ⟨L,hL⟩
    exact ((positive_trace_iff_basis hC b).mp hL).1
  · intro h
    exact ⟨_,(positive_trace_iff_basis hC b).mpr ⟨h,le_rfl⟩⟩

end Hyponormal.Frames
