module

public import Hyponormal.FormDet
public import Hyponormal.Galerkin

@[expose] public section


/-! # Exact finite sections in Lemma 2.2

Write B for the compressed regularized normal matrix and
F for the matrix with entries ⟪b i,D (v j)⟫. A Galerkin solve has
coordinate matrix B⁻¹ F. The determinant of the compression to v
is therefore det (B + F F*) / det B. The difference between the
full numerator and B + F F* is a Gram matrix of projection errors.
-/
open Matrix ContinuousLinearMap
open scoped Matrix ComplexOrder InnerProductSpace ComplexConjugate
noncomputable section
namespace Hyponormal.CutMatrix
open Galerkin

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
  (E : Submodule ℂ H) [FiniteDimensional ℂ E] (b : OrthonormalBasis ι ℂ E)
  (P : H →L[ℂ] H) (D : K →L[ℂ] H) {r : ℝ}

def W (hr : 0 < r) : K →L[ℂ] K :=
  1 + (adjoint D).comp ((R E (adjoint P) hr).comp D)

def B (r : ℝ) : Matrix ι ι ℂ :=
  Finite.shift (r^2) (Finite.gramMat fun i => adjoint P (b i))

def F (v : κ → K) : Matrix ι κ ℂ :=
  .of (fun i j => ⟪(b i : H),D (v j)⟫_ℂ)

def U (hr : 0 < r) (v : κ → K) : Matrix ι κ ℂ :=
  .of (fun i j => ⟪(b i : H),R E (adjoint P) hr (D (v j))⟫_ℂ)

omit [FiniteDimensional ℂ E] in
lemma positive (hr : 0 < r) : (B E b P r).PosDef :=
  Finite.shift_pos (sq_pos_of_pos hr) (Finite.gram_psd _)

omit [FiniteDimensional ℂ E] in
lemma B_apply (i j : ι) :
    B E b P r i j = ⟪(b i : H),Correction.normalOp (adjoint P) r (b j)⟫_ℂ := by
  rw [Correction.normalOp_apply,inner_add_right,adjoint_inner_right,← Complex.coe_smul,
    inner_smul_right,(orthonormal_iff_ite.mp (basis_orthonormal E b) i j)]
  simp only [B,Finite.shift,Finite.gramMat,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
    Matrix.of_apply,smul_eq_mul]
  rw [add_comm]

omit [DecidableEq ι] in
lemma expand (hr : 0 < r) (x : H) :
    ∑ i, ⟪(b i : H),R E (adjoint P) hr x⟫_ℂ • (b i : H) = R E (adjoint P) hr x := by
  have h := congrArg E.subtype (b.sum_repr' ((cutEquiv E (adjoint P) hr).symm
    (E.orthogonalProjectionOnto x)))
  rw [map_sum] at h
  simp only [map_smul, Submodule.coe_inner] at h
  exact h

omit [DecidableEq ι] in
lemma equation (hr : 0 < r) (i : ι) (x : H) :
    ⟪(b i : H),Correction.normalOp (adjoint P) r (R E (adjoint P) hr x)⟫_ℂ =
      ⟪(b i : H),x⟫_ℂ := by
  have h (y : H) : ⟪(b i : H),y⟫_ℂ = ⟪(b i : H),(E.orthogonalProjectionOnto y : H)⟫_ℂ := by
    have q := (E.mem_orthogonal _).mp (E.sub_starProjection_mem_orthogonal y) _
      (b i).property
    rwa [inner_sub_right,sub_eq_zero] at q
  have eq : E.orthogonalProjectionOnto (Correction.normalOp (adjoint P) r (R E (adjoint P) hr x)) =
      E.orthogonalProjectionOnto x := (cutEquiv E (adjoint P) hr).apply_symm_apply _
  rw [h (Correction.normalOp _ _ _),eq,← h x]

omit [Fintype κ] [DecidableEq κ] [CompleteSpace K] in
theorem solve (hr : 0 < r) (v : κ → K) :
    B E b P r * U E b P D hr v = F E b D v := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [B_apply,U,F,Matrix.of_apply]
  conv_rhs => rw [← equation E b P hr i (D (v j))]
  conv_rhs =>
    rw [← expand E b P hr (D (v j))]
  rw [map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,inner_smul_right,mul_comm]

omit [Fintype κ] [DecidableEq κ] [CompleteSpace K] in
lemma solve_inv (hr : 0 < r) (v : κ → K) :
    U E b P D hr v = (B E b P r)⁻¹ * F E b D v := by
  rw [← solve E b P D hr v, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (positive E b P hr).det_pos.ne'.isUnit, Matrix.one_mul]

omit [Fintype κ] in
theorem compression_eq (hr : 0 < r) {v : κ → K} (hv : Orthonormal ℂ v) :
    FormDet.compression (W E P D hr) v =
      1 + (F E b D v)ᴴ * (B E b P r)⁻¹ * F E b D v := by
  rw [Matrix.mul_assoc,← solve_inv E b P D hr v]
  ext i j
  change ⟪v i,v j + adjoint D (R E (adjoint P) hr (D (v j)))⟫_ℂ =
    (1 : Matrix κ κ ℂ) i j + ((F E b D v)ᴴ * U E b P D hr v) i j
  rw [inner_add_right,orthonormal_iff_ite.mp hv,Matrix.one_apply,adjoint_inner_right,
    Matrix.mul_apply,← expand E b P hr (D (v j)),inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_right,mul_comm]
  change _ = conj ⟪(b k : H), D (v i)⟫_ℂ * _
  rw [inner_conj_symm]
  rfl

/-- Perturbation identity for an arbitrary finite orthonormal section. -/
theorem determinant (hr : 0 < r) {v : κ → K} (hv : Orthonormal ℂ v) :
    (B E b P r + F E b D v * (F E b D v)ᴴ).det =
      (B E b P r).det * (FormDet.compression (W E P D hr) v).det := by
  rw [Finite.det_update (positive E b P hr),compression_eq E b P D hr hv]
  rfl

def tail (v : κ → K) (x : K) : K :=
  x - ∑ j, ⟪v j,x⟫_ℂ • v j

omit [DecidableEq κ] [CompleteSpace K] in
lemma tail_inner {v : κ → K} (hv : Orthonormal ℂ v) (x : K) (j : κ) :
    ⟪tail v x,v j⟫_ℂ = 0 := by
  rw [← inner_conj_symm,tail,inner_sub_right,hv.inner_right_fintype,sub_self,map_zero]

omit [DecidableEq κ] [CompleteSpace K] in
lemma tail_inner_tail {v : κ → K} (hv : Orthonormal ℂ v) (x y : K) :
    ⟪tail v x,tail v y⟫_ℂ = ⟪tail v x,y⟫_ℂ := by
  rw [show tail v y = y - ∑ j, ⟪v j,y⟫_ℂ • v j from rfl,inner_sub_right,inner_sum]
  simp [inner_smul_right,tail_inner hv]

omit [DecidableEq κ] [CompleteSpace K] in
lemma tail_zero {v : κ → K} (hv : Orthonormal ℂ v) (x : K)
    (hx : x ∈ Submodule.span ℂ (Set.range v)) : tail v x = 0 := by
  have he : ∀ y ∈ Submodule.span ℂ (Set.range v), ⟪tail v x,y⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact tail_inner hv x i
    | zero => rw [inner_zero_right]
    | add y z _ _ ih jh => rw [inner_add_right,ih,jh,add_zero]
    | smul c y _ ih => rw [inner_smul_right,ih,mul_zero]
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp ((tail_inner_tail hv x x).trans (he x hx))

omit [FiniteDimensional ℂ E] [DecidableEq ι] [DecidableEq κ] in
lemma diff_gram {v : κ → K} (hv : Orthonormal ℂ v) :
    Finite.gramMat (fun i => adjoint D (b i)) - F E b D v * (F E b D v)ᴴ =
      Finite.gramMat (fun i => tail v (adjoint D (b i))) := by
  ext i j
  change ⟪adjoint D (b i),adjoint D (b j)⟫_ℂ - (F E b D v * (F E b D v)ᴴ) i j =
    ⟪tail v (adjoint D (b i)),tail v (adjoint D (b j))⟫_ℂ
  rw [tail_inner_tail hv,tail,inner_sub_left,sum_inner,Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_left,adjoint_inner_right,adjoint_inner_right]
  change ⟪(b i : H),D (v k)⟫_ℂ * conj ⟪(b j : H),D (v k)⟫_ℂ =
    conj ⟪D (v k),(b i:H)⟫_ℂ * ⟪D (v k),(b j:H)⟫_ℂ
  rw [inner_conj_symm,inner_conj_symm]

def X (r : ℝ) : Matrix ι ι ℂ :=
  Finite.shift (r^2) (Finite.gramMat fun i => P (b i))

omit [FiniteDimensional ℂ E] in
lemma gram_relation (hc : commutator P = D.comp (adjoint D)) (r : ℝ) :
    X E b P r = B E b P r + Finite.gramMat (fun i => adjoint D (b i)) := by
  unfold X B Finite.shift
  rw [add_assoc]
  congr 1
  ext i j
  change ⟪P (b i),P (b j)⟫_ℂ = ⟪adjoint P (b i),adjoint P (b j)⟫_ℂ +
    ⟪adjoint D (b i),adjoint D (b j)⟫_ℂ
  have h := congrArg (fun L : H →L[ℂ] H => ⟪L (b i),(b j:H)⟫_ℂ) hc
  change ⟪commutator P (b i),(b j:H)⟫_ℂ = ⟪D (adjoint D (b i)),(b j:H)⟫_ℂ at h
  rw [commutator,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,inner_sub_left,
    adjoint_inner_left,← adjoint_inner_right P (adjoint P (b i)) (b j),
    ← adjoint_inner_right D] at h
  exact sub_eq_iff_eq_add'.mp h

/-- Every finite orthonormal compression is bounded above by the quotient
of the two regularized Gram determinants on E. -/
theorem section_le (hr : 0 < r) (hc : commutator P = D.comp (adjoint D))
    {v : κ → K} (hv : Orthonormal ℂ v) :
    (FormDet.compression (W E P D hr) v).det.re ≤
      Finite.ratio (Finite.gramMat fun i => P (b i))
        (Finite.gramMat fun i => adjoint P (b i)) r := by
  let M := F E b D v
  have hp := positive E b P hr
  have hd : (X E b P r - (B E b P r + M * Mᴴ)).PosSemidef := by
    rw [gram_relation E b P D hc r, add_sub_add_left_eq_sub]
    unfold M
    rw [diff_gram E b D hv]
    exact Finite.gram_psd _
  have he := Finite.det_mono (hp.add_posSemidef (posSemidef_self_mul_conjTranspose M)) hd
  have hdet := (Complex.le_def.mp he).1
  change (FormDet.compression (W E P D hr) v).det.re ≤
    ((X E b P r).det / (B E b P r).det).re
  apply le_of_mul_le_mul_left _ (show 0 < (B E b P r).det.re from
    (Complex.lt_def.mp hp.det_pos).1)
  rw [← FormDet.re_mul_det hp,← FormDet.re_mul_det hp,mul_div_cancel₀ _ hp.det_pos.ne',
    ← determinant E b P D hr hv]
  exact hdet

/-- Equality when the section contains the adjoint image of E. -/
theorem section_eq (hr : 0 < r) (hc : commutator P = D.comp (adjoint D))
    {v : κ → K} (hv : Orthonormal ℂ v)
    (hspan : ∀ x : E, adjoint D x ∈ Submodule.span ℂ (Set.range v)) :
    (FormDet.compression (W E P D hr) v).det.re =
      Finite.ratio (Finite.gramMat fun i => P (b i))
        (Finite.gramMat fun i => adjoint P (b i)) r := by
  have hM : Finite.gramMat (fun i => adjoint D (b i)) = F E b D v * (F E b D v)ᴴ := by
    apply sub_eq_zero.mp
    rw [diff_gram E b D hv]
    ext i j
    change ⟪tail v (adjoint D (b i)),tail v (adjoint D (b j))⟫_ℂ = 0
    rw [tail_zero hv _ (hspan (b i)),inner_zero_left]
  change (FormDet.compression (W E P D hr) v).det.re =
    ((X E b P r).det / (B E b P r).det).re
  rw [gram_relation E b P D hc,hM,determinant E b P D hr hv,
    mul_div_cancel_left₀ _ (positive E b P hr).det_pos.ne']

/-- The supremum for W is attained on the finite-dimensional space
D* E, including the case of a zero-dimensional image. -/
theorem greatest (hr : 0 < r) (hc : commutator P = D.comp (adjoint D)) :
    IsGreatest (FormDet.sections (W E P D hr))
      (Finite.ratio (Finite.gramMat fun i => P (b i))
        (Finite.gramMat fun i => adjoint P (b i)) r) := by
  constructor
  · let L := ((adjoint D).comp E.subtypeL).toLinearMap
    let S := LinearMap.range L
    have : FiniteDimensional ℂ S := L.finiteDimensional_range
    let a := stdOrthonormalBasis ℂ S
    let v := fun i => (a i : K)
    have hv : Orthonormal ℂ v := basis_orthonormal S a
    refine ⟨_,inferInstance,inferInstance,v,hv,section_eq E b P D hr hc hv ?_⟩
    intro x
    let y : S := ⟨adjoint D x, ⟨x,rfl⟩⟩
    have hy := congrArg S.subtype (a.sum_repr' y)
    rw [map_sum] at hy
    change S.subtype y ∈ Submodule.span ℂ (Set.range v)
    rw [← hy]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · rintro _ ⟨κ,_,_,v,hv,rfl⟩
    exact section_le E b P D hr hc hv

end Hyponormal.CutMatrix
