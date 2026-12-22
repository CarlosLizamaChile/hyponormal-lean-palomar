module

public import Hyponormal.Fredholm
public import Hyponormal.TraceBound

@[expose] public section


/-! # Positive trace class and the Fredholm determinant

The trace test is necessary and sufficient for boundedness of the
determinants of the finite compressions of A ≥ I. On any diagonalizing
Hilbert basis the determinant also has the usual product formula.
-/

noncomputable section
open Filter Topology Matrix
open scoped InnerProductSpace ComplexOrder
namespace Hyponormal.Frames
open FormDet
variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private lemma sum_prod (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) (s : Finset n) :
    1 + ∑ i ∈ s, d i ≤ ∏ i ∈ s, (1+d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith [hd i]))
    nlinarith [mul_nonneg (hd i) (Finset.sum_nonneg (s := s) fun j _ => hd j)]

private lemma lower {M : Matrix n n ℂ} (hm : M.PosSemidef) :
    1 + M.trace.re ≤ (1 + M).det.re := by
  let U : Matrix n n ℂ := hm.1.eigenvectorUnitary
  let d : n → ℂ := RCLike.ofReal ∘ hm.1.eigenvalues
  have hu : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hm.1.eigenvectorUnitary.2
  have hv : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hm.1.eigenvectorUnitary.2
  have ht : M.trace = ∑ i, d i := by
    calc
      _ = (U * diagonal d * star U).trace := congrArg Matrix.trace hm.1.spectral_theorem
      _ = _ := by rw [trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal]
  have diag : 1 + M = U * diagonal (1 + d) * star U := by
    have hd : diagonal (1 + d) = diagonal (1 : n → ℂ) + diagonal d := (diagonal_add _ _).symm
    have ho : diagonal (1 : n → ℂ) = 1 := diagonal_one
    rw [hd,Matrix.mul_add,Matrix.add_mul,ho,Matrix.mul_one,hu]
    exact congrArg (fun X : Matrix n n ℂ => 1 + X) hm.1.spectral_theorem
  have hdet : (1 + M).det = (↑(∏ i, (1+hm.1.eigenvalues i)) : ℂ) := by
    rw [diag,det_mul_right_comm,hu,Matrix.one_mul,det_diagonal,Complex.ofReal_prod]
    simp only [Complex.ofReal_add,Complex.ofReal_one,Pi.add_apply,Pi.one_apply]
    rfl
  rw [ht,Complex.re_sum,hdet,Complex.ofReal_re]
  exact sum_prod _ hm.eigenvalues_nonneg _

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : K →L[ℂ] K} {ι : Type*}

omit [CompleteSpace K] [DecidableEq n] in
private lemma trace_diagonal_defect (A : K →L[ℂ] K) {v : n → K} (hv : Orthonormal ℂ v) :
    ∑ i, (⟪v i,(A-1) (v i)⟫_ℂ).re = ∑ i, ((compression A v i i).re - 1) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_apply,one_apply_eq_self,inner_sub_right,
    Complex.sub_re,show (⟪v i,v i⟫_ℂ).re = ‖v i‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _,
    hv.1 i,one_pow]
  rfl

theorem bounded_iff_trace (ha : (A-1).IsPositive) :
    BddAbove (sections A) ↔ ∃ L, PositiveTraceBound (A-1) L := by
  classical
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c-1,?_⟩
    intro m _ v hv
    have h := lower (compression_ge_one ha hv)
    rw [add_sub_cancel,Matrix.trace,Complex.re_sum] at h
    have ht : ∑ i, ((compression A v - 1) i i).re =
        ∑ i, ((compression A v i i).re - 1) := by simp
    change 1 + (∑ i, ((compression A v - 1) i i).re) ≤ _ at h
    rw [ht] at h
    rw [trace_diagonal_defect A hv,le_sub_iff_add_le,add_comm]
    exact h.trans (hc (section_mem A hv))
  · rintro ⟨L,hL⟩
    refine ⟨Real.exp L,?_⟩
    rintro _ ⟨m,fi,di,v,hv,rfl⟩
    refine (det_trace (compression_pos ha hv)).trans (Real.exp_le_exp.mpr ?_)
    rw [← trace_diagonal_defect A hv]
    exact hL v hv

theorem bounded_iff_summable (ha : (A-1).IsPositive) (b : HilbertBasis ι ℂ K) :
    BddAbove (sections A) ↔ Summable (fun i => (⟪b i,(A-1) (b i)⟫_ℂ).re) :=
  (bounded_iff_trace ha).trans (trace_class_iff_summable ha b)

theorem fredholm_domain (ha : (A-1).IsPositive) :
    (∃ t, FredholmLimit A t) ↔ ∃ L, PositiveTraceBound (A-1) L := by
  rw [← bounded_iff_trace ha]
  exact ⟨fun ⟨t,h⟩ => ⟨t,((fredholm_iff ha).mp h).1⟩,
    fun hb => ⟨_,fredholm_limit ha hb⟩⟩

theorem product_formula (ha : (A-1).IsPositive) (hb : BddAbove (sections A))
    (b : HilbertBasis ι ℂ K) (d : ι → ℝ)
    (hd : ∀ i, (A-1) (b i) = (d i : ℂ) • b i) :
    HasProd (fun i => 1 + d i) (FormDet.det A) := by
  refine (tendsto_basis b ha hb).congr' (Eventually.of_forall ?_)
  intro s
  let k : Fin s.card → ι := fun i => (s.equivFin.symm i).val
  have he (i : ι) : A (b i) = ((↑(1+d i) : ℂ)) • b i := by
    have h := hd i
    rw [sub_apply,one_apply_eq_self,sub_eq_iff_eq_add] at h
    rw [h,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,add_comm]
  have hdiag : compression A (basisFrame b s).v =
      diagonal (fun i => (↑(1+d (k i)) : ℂ)) := by
    ext i j
    change ⟪(basisFrame b s).v i,A (b (k j))⟫_ℂ = _
    rw [he,inner_smul_right]
    erw [diagonal_apply]
    change _ * ⟪(basisFrame b s).v i,(basisFrame b s).v j⟫_ℂ = _
    rw [orthonormal_iff_ite.mp (basisFrame b s).orth]
    split_ifs with h h' h''
    · simp [h]
    · exact False.elim (h' h)
    · exact False.elim (h h'')
    · exact mul_zero _
  rw [hdiag]
  erw [det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]
  change _ = ∏ i ∈ s, (1 + d i)
  rw [← Finset.prod_attach s (fun i => 1+d i)]
  exact Fintype.prod_equiv s.equivFin.symm _ (fun i => 1+d i.val) (fun _ => rfl)

theorem det_eq_tprod (ha : (A-1).IsPositive) (hb : BddAbove (sections A))
    (b : HilbertBasis ι ℂ K) (d : ι → ℝ)
    (hd : ∀ i, (A-1) (b i) = (d i : ℂ) • b i) :
    FormDet.det A = ∏' i, (1 + d i) :=
  (product_formula ha hb b d hd).tprod_eq.symm

end Hyponormal.Frames
