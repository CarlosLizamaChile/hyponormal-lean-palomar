module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.Abel
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! # Finite matrices in Lemma 2.2

We write s = r² and use the partial order on ℂ. The index types of A, W
and D are independent and finite, with no restriction on cardinalities.
The passage to Fredholm determinants is separate.
-/

open Matrix
open scoped Matrix ComplexOrder MatrixOrder
noncomputable section

namespace Hyponormal.Finite

variable {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

def shift (s : ℝ) (M : Matrix n n ℂ) := (s : ℂ) • (1 : Matrix n n ℂ) + M

def perturb (M : Matrix n n ℂ) (U : Matrix n m ℂ) : ℂ :=
  (1 + Uᴴ * M⁻¹ * U).det

def column (v : n → ℂ) := replicateCol Unit v

def rankOne (v : n → ℂ) := column v * (column v)ᴴ

def quad (M : Matrix n n ℂ) (v : n → ℂ) := star v ⬝ᵥ (M *ᵥ v)

omit [Fintype n] in
lemma shift_pos {s : ℝ} (hs : 0 < s) {M : Matrix n n ℂ} (hm : M.PosSemidef) :
    (shift s M).PosDef := by
  unfold shift
  rw [smul_one_eq_diagonal]
  exact (PosDef.diagonal (fun _ => Complex.zero_lt_real.mpr hs)).add_posSemidef hm

omit [DecidableEq n] [Fintype n] in
lemma rankOne_psd (v : n → ℂ) : (rankOne v).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

lemma rank_one_formula (M : Matrix n n ℂ) (v : n → ℂ) :
    perturb M (column v) = 1 + quad M⁻¹ v := by
  unfold perturb column quad
  rw [conjTranspose_replicateCol, Matrix.mul_assoc, ← replicateCol_mulVec,
    det_unique, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.replicateRow_mul_replicateCol_apply]

/-- The two unperturbed factors cancel without commuting A with its adjoint. -/
theorem cancel_bases {s : ℝ} (hs : 0 < s) (A : Matrix n n ℂ) :
    (shift s (Aᴴ * A)).det = (shift s (A * Aᴴ)).det := by
  have h : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have aux (B C : Matrix n n ℂ) :
      shift s (B * C) = (s : ℂ) • (1 + ((s : ℂ)⁻¹ • B) * C) := by
    rw [Matrix.smul_mul, smul_add, smul_smul, mul_inv_cancel₀ h, one_smul]
    rfl
  rw [aux, aux, det_smul, det_smul, det_one_add_mul_comm, Matrix.mul_smul,
    Matrix.smul_mul]

lemma det_update {M : Matrix n n ℂ} (hm : M.PosDef) (W : Matrix n m ℂ) :
    (M + W * Wᴴ).det = M.det * perturb M W :=
  Matrix.det_add_mul W Wᴴ hm.det_pos.ne'.isUnit

lemma det_lower {M : Matrix n n ℂ} (hm : M.PosSemidef) : 1 ≤ (1 + M).det := by
  let U : Matrix n n ℂ := hm.1.eigenvectorUnitary
  let d : n → ℂ := RCLike.ofReal ∘ hm.1.eigenvalues
  have diag : 1 + M = U * diagonal (1 + d) * star U := by
    have hd : diagonal (1 + d) = diagonal (1 : n → ℂ) + diagonal d := (diagonal_add _ _).symm
    rw [hd, Matrix.mul_add, Matrix.add_mul]
    have hu : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hm.1.eigenvectorUnitary.2
    have ho : (diagonal (1 : n → ℂ)) = 1 := diagonal_one
    rw [ho, Matrix.mul_one, hu]
    have ht := hm.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at ht
    exact congrArg (fun X => 1 + X) ht
  rw [diag, det_mul_right_comm]
  have hu : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hm.1.eigenvectorUnitary.2
  rw [hu, Matrix.one_mul, det_diagonal]
  refine Finset.prod_induction _ (fun x : ℂ => 1 ≤ x) (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl ?_
  intro i hi
  simp only [Pi.add_apply, Pi.one_apply, le_add_iff_nonneg_right]
  exact Complex.zero_le_real.mpr (hm.eigenvalues_nonneg i)

lemma perturb_lower {M : Matrix n n ℂ} (hm : M.PosDef) (U : Matrix n m ℂ) :
    1 ≤ perturb M U :=
  det_lower (hm.inv.posSemidef.conjTranspose_mul_mul_same U)

/-- Equation (2.3) at fixed s = r². D and W can be rectangular. -/
theorem determinant_formula {s : ℝ} (hs : 0 < s) (A : Matrix n n ℂ) (v : n → ℂ)
    (W : Matrix n m ℂ) (D : Matrix n k ℂ)
    (defect : Aᴴ * A + rankOne v = A * Aᴴ + W * Wᴴ + D * Dᴴ) :
    let X := shift s (Aᴴ * A + rankOne v)
    let Y := shift s (A * Aᴴ + W * Wᴴ)
    perturb Y D = X.det / Y.det ∧
    X.det / Y.det =
      (1 + quad (shift s (Aᴴ * A))⁻¹ v) / perturb (shift s (A * Aᴴ)) W := by
  dsimp only
  have hx := shift_pos hs (posSemidef_conjTranspose_mul_self A)
  have hy := shift_pos hs (posSemidef_self_mul_conjTranspose A)
  have hY := shift_pos hs ((posSemidef_self_mul_conjTranspose A).add
    (posSemidef_self_mul_conjTranspose W))
  have hsadd (B C : Matrix n n ℂ) : shift s (B+C) = shift s B + C :=
    (add_assoc _ _ _).symm
  constructor
  · rw [defect, hsadd _ (D * Dᴴ), det_update hY, mul_div_cancel_left₀ _ hY.det_pos.ne']
  · rw [hsadd, hsadd, rankOne, det_update hx, det_update hy, rank_one_formula,
      cancel_bases hs, mul_div_mul_left _ _ hy.det_pos.ne']


/-- Determinant monotonicity via a Gram factor of the positive difference. -/
theorem det_mono {A B : Matrix n n ℂ} (ha : A.PosDef) (hd : (B-A).PosSemidef) :
    A.det ≤ B.det := by
  obtain ⟨W, hw⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.nonneg
  rw [Matrix.star_eq_conjTranspose] at hw
  have he : B = A + Wᴴ * (Wᴴ)ᴴ := by rw [conjTranspose_conjTranspose, ← hw, add_sub_cancel]
  rw [he, det_update ha]
  exact le_mul_of_one_le_right ha.det_pos.le (perturb_lower ha Wᴴ)

/-- Order reversal for two inverse matrices. We complete squares,
without assuming that the positive matrices commute. -/
theorem inv_antitone {A B : Matrix n n ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (hd : (B-A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have h := (ha.posSemidef.conjTranspose_mul_mul_same (A⁻¹ - B⁻¹)).add
    (hd.conjTranspose_mul_mul_same B⁻¹)
  rw [conjTranspose_sub, ha.inv.1.eq, hb.inv.1.eq, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.mul_sub B⁻¹ B A, Matrix.sub_mul,
    A.nonsing_inv_mul ha.det_pos.ne'.isUnit, B.nonsing_inv_mul hb.det_pos.ne'.isUnit,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc,
    A.mul_nonsing_inv ha.det_pos.ne'.isUnit, Matrix.mul_one] at h
  convert! h using 1
  abel

omit [Fintype n] in
lemma shift_diff (M : Matrix n n ℂ) {s t : ℝ} (hst : s ≤ t) :
    (shift t M - shift s M).PosSemidef := by
  rw [shift, shift, add_sub_add_right_eq_sub, ← sub_smul, ← Complex.ofReal_sub,
    smul_one_eq_diagonal]
  exact posSemidef_diagonal_iff.mpr fun _ => Complex.zero_le_real.mpr (sub_nonneg.mpr hst)

lemma perturb_antitone {M : Matrix n n ℂ} (hm : M.PosSemidef) (W : Matrix n m ℂ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    perturb (shift t M) W ≤ perturb (shift s M) W := by
  have ht := shift_pos (hs.trans_le hst) hm
  have h := inv_antitone (shift_pos hs hm) ht (shift_diff M hst)
  apply det_mono (PosDef.one.add_posSemidef
    (ht.inv.posSemidef.conjTranspose_mul_mul_same W))
  rw [add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact h.conjTranspose_mul_mul_same W

omit [DecidableEq n] in
lemma quad_mono {A B : Matrix n n ℂ} (hd : (B-A).PosSemidef) (v : n → ℂ) :
    quad A v ≤ quad B v := by
  apply sub_nonneg.mp
  simpa only [quad, Matrix.sub_mulVec, dotProduct_sub] using hd.dotProduct_mulVec_nonneg v

lemma quad_upper {M : Matrix n n ℂ} (hm : M.PosSemidef) (v : n → ℂ)
    {s : ℝ} (hs : 0 < s) :
    quad (shift s M)⁻¹ v ≤ (↑s : ℂ)⁻¹ * (star v ⬝ᵥ v) := by
  have hp : ((s : ℂ) • (1 : Matrix n n ℂ)).PosDef := by
    rw [smul_one_eq_diagonal]
    exact PosDef.diagonal fun _ => Complex.zero_lt_real.mpr hs
  have hh := inv_antitone hp (shift_pos hs hm) (by rw [shift, add_sub_cancel_left]; exact hm)
  have he : ((s : ℂ) • (1 : Matrix n n ℂ))⁻¹ = (s : ℂ)⁻¹ • (1 : Matrix n n ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr hs.ne'), one_smul, Matrix.one_mul]
  have h := quad_mono hh v
  rw [he, quad, quad, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at h
  exact h


omit [DecidableEq n] in
lemma scale_psd {M : Matrix n n ℂ} (hm : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hm.1.eq]
    simp
  · intro v
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hc) (hm.dotProduct_mulVec_nonneg v)

lemma inv_scale {M : Matrix n n ℂ} (hm : M.PosSemidef) {s : ℝ} (hs : 0 < s) :
    (1 + ((s⁻¹ : ℝ) : ℂ) • M)⁻¹ = (s : ℂ) • (shift s M)⁻¹ := by
  have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have he : 1 + ((s⁻¹ : ℝ) : ℂ) • M = (s : ℂ)⁻¹ • shift s M := by
    rw [shift, smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul, Complex.ofReal_inv]
  apply Matrix.inv_eq_right_inv
  rw [he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn, one_smul,
    Matrix.mul_nonsing_inv _ (shift_pos hs hm).det_pos.ne'.isUnit]

/-- Multiplication by s reverses the monotonicity of the regularized inverse. -/
theorem scaled_quad {M : Matrix n n ℂ} (hm : M.PosSemidef) (v : n → ℂ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (s : ℂ) * quad (shift s M)⁻¹ v ≤ (t : ℂ) * quad (shift t M)⁻¹ v := by
  have ht := hs.trans_le hst
  have hh := inv_antitone
    (PosDef.one.add_posSemidef (scale_psd hm (inv_nonneg.mpr ht.le)))
    (PosDef.one.add_posSemidef (scale_psd hm (inv_nonneg.mpr hs.le)))
    (by
      rw [add_sub_add_left_eq_sub, ← sub_smul, ← Complex.ofReal_sub]
      exact scale_psd hm (sub_nonneg.mpr (inv_anti₀ hs hst)))
  have h := quad_mono hh v
  rw [inv_scale hm hs, inv_scale hm ht, quad, quad, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul] at h
  exact h


/-- Real values of the finite perturbation determinant and its two factors.
All determinants used below are positive in the complex partial order. -/
def dn (A : Matrix n n ℂ) (W : Matrix n m ℂ) (D : Matrix n k ℂ) (s : ℝ) :=
  (perturb (shift s (A * Aᴴ + W * Wᴴ)) D).re

def denom (A : Matrix n n ℂ) (W : Matrix n m ℂ) (s : ℝ) :=
  (perturb (shift s (A * Aᴴ)) W).re

def numer (A : Matrix n n ℂ) (v : n → ℂ) (s : ℝ) :=
  1 + (quad (shift s (Aᴴ * A))⁻¹ v).re

omit [DecidableEq m] in
theorem dn_lower (A : Matrix n n ℂ) (W : Matrix n m ℂ) (D : Matrix n k ℂ)
    {s : ℝ} (hs : 0 < s) : 1 ≤ dn A W D s :=
  (Complex.le_def.mp (perturb_lower (shift_pos hs ((posSemidef_self_mul_conjTranspose A).add
    (posSemidef_self_mul_conjTranspose W))) D)).1

theorem denom_lower (A : Matrix n n ℂ) (W : Matrix n m ℂ)
    {s : ℝ} (hs : 0 < s) : 1 ≤ denom A W s :=
  (Complex.le_def.mp (perturb_lower
    (shift_pos hs (posSemidef_self_mul_conjTranspose A)) W)).1

theorem numer_lower (A : Matrix n n ℂ) (v : n → ℂ)
    {s : ℝ} (hs : 0 < s) : 1 ≤ numer A v s :=
  le_add_of_nonneg_right
    ((shift_pos hs (posSemidef_conjTranspose_mul_self A)).inv.posSemidef.re_dotProduct_nonneg v)

theorem real_formula (A : Matrix n n ℂ) (v : n → ℂ) (W : Matrix n m ℂ)
    (D : Matrix n k ℂ)
    (defect : Aᴴ * A + rankOne v = A * Aᴴ + W * Wᴴ + D * Dᴴ)
    {s : ℝ} (hs : 0 < s) : dn A W D s = numer A v s / denom A W s := by
  have eqn := determinant_formula hs A v W D defect
  have hd := perturb_lower (shift_pos hs (posSemidef_self_mul_conjTranspose A)) W
  have hd' := (zero_lt_one.trans_le hd).ne'
  have hi := (Complex.le_def.mp hd).2.symm
  have h := congrArg Complex.re ((eq_div_iff hd').mp (eqn.1.trans eqn.2))
  rw [Complex.mul_re, hi, Complex.one_im, mul_zero, sub_zero, Complex.add_re, Complex.one_re] at h
  exact (eq_div_iff (zero_lt_one.trans_le (denom_lower A W hs)).ne').mpr h

lemma numer_upper (A : Matrix n n ℂ) (v : n → ℂ) {s : ℝ} (hs : 0 < s) :
    numer A v s ≤ 1 + (star v ⬝ᵥ v).re / s := by
  apply add_le_add le_rfl
  have h := (Complex.le_def.mp (quad_upper (posSemidef_conjTranspose_mul_self A) v hs)).1
  rwa [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, inv_mul_eq_div] at h

lemma numer_scaled (A : Matrix n n ℂ) (v : n → ℂ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    s * numer A v s ≤ t * numer A v t := by
  have h := (Complex.le_def.mp (scaled_quad (posSemidef_conjTranspose_mul_self A) v hs hst)).1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  unfold numer
  linarith only [h, hst]

/-- Both bounds in (2.2), with s = r², t = R² and L ≥ ‖v‖₂². -/
theorem determinant_bounds (A : Matrix n n ℂ) (v : n → ℂ) (W : Matrix n m ℂ)
    (D : Matrix n k ℂ)
    (defect : Aᴴ * A + rankOne v = A * Aᴴ + W * Wᴴ + D * Dᴴ)
    {s t L : ℝ} (hs : 0 < s) (hst : s ≤ t) (hv : (star v ⬝ᵥ v).re ≤ L) :
    1 ≤ dn A W D s ∧ dn A W D s ≤ 1 + L / s ∧
      s * dn A W D s ≤ t * dn A W D t := by
  have ht := hs.trans_le hst
  have hd := denom_lower A W hs
  have he := denom_lower A W ht
  have hn := zero_le_one.trans (numer_lower A v hs)
  have hde : denom A W t ≤ denom A W s :=
    (Complex.le_def.mp (perturb_antitone (posSemidef_self_mul_conjTranspose A) W hs hst)).1
  refine ⟨dn_lower A W D hs, ?_, ?_⟩
  · rw [real_formula A v W D defect hs]
    exact (div_le_self hn hd).trans ((numer_upper A v hs).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right hv hs.le)))
  · rw [real_formula A v W D defect hs, real_formula A v W D defect ht,
      ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg ht.le
      (zero_le_one.trans (numer_lower A v ht))) (numer_scaled A v hs hst) (zero_lt_one.trans_le he) hde


/-- Finite ratio for arbitrary positive compressions, with the actual radius. -/
def ratio (X Y : Matrix n n ℂ) (r : ℝ) :=
  ((shift (r^2) X).det / (shift (r^2) Y).det).re

omit [DecidableEq n] in
lemma gram {M : Matrix n n ℂ} (hm : M.PosSemidef) :
    ∃ W : Matrix n n ℂ, M = W * Wᴴ := by
  classical
  obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  rw [Matrix.star_eq_conjTranspose] at hW
  exact ⟨Wᴴ, by rw [conjTranspose_conjTranspose, ← hW]⟩

/-- This version only needs the compressed differences, so the original
operators giving the two Gram terms may have infinite-dimensional domains. -/
theorem ratio_bounds (A X Y : Matrix n n ℂ) (v : n → ℂ)
    (hx : X = Aᴴ * A + rankOne v) (hy : (Y - A * Aᴴ).PosSemidef)
    (hd : (X - Y).PosSemidef)
    {r R L : ℝ} (hr : 0 < r) (hR : r ≤ R) (hv : (star v ⬝ᵥ v).re ≤ L) :
    1 ≤ ratio X Y r ∧ ratio X Y r ≤ 1 + L / r^2 ∧
      r^2 * ratio X Y r ≤ R^2 * ratio X Y R := by
  obtain ⟨W, hw⟩ := gram hy
  obtain ⟨D, hd'⟩ := gram hd
  have he : A * Aᴴ + W * Wᴴ = Y := by rw [← hw, add_sub_cancel]
  have defect : Aᴴ * A + rankOne v = A * Aᴴ + W * Wᴴ + D * Dᴴ := by
    rw [he, ← hd', add_sub_cancel, ← hx]
  have heq (t : ℝ) (ht : 0 < t) : ratio X Y t = dn A W D (t^2) := by
    have h := (determinant_formula (sq_pos_of_pos ht) A v W D defect).1
    unfold ratio dn
    rw [h, he, ← hx]
  rw [heq r hr, heq R (hr.trans_le hR)]
  exact determinant_bounds A v W D defect (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hR 2) hv

omit [DecidableEq n] in
lemma star_dot_self (v : n → ℂ) : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖^2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((starRingEnd ℂ) (v i) * v i).re = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Radius formulation with an explicit Euclidean norm bound for v. -/
theorem ratio_bounds_norm (A X Y : Matrix n n ℂ) (v : n → ℂ)
    (hx : X = Aᴴ * A + rankOne v) (hy : (Y - A * Aᴴ).PosSemidef)
    (hd : (X - Y).PosSemidef)
    {r R M : ℝ} (hr : 0 < r) (hR : r ≤ R) (hv : ∑ i, ‖v i‖ ^ 2 ≤ M ^ 2) :
    1 ≤ ratio X Y r ∧ ratio X Y r ≤ 1 + M^2 / r^2 ∧
      r^2 * ratio X Y r ≤ R^2 * ratio X Y R :=
  ratio_bounds A X Y v hx hy hd hr hR ((star_dot_self v).le.trans hv)

section Gram
open scoped InnerProductSpace ComplexConjugate

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Gram matrices formed in a possibly infinite dimensional ambient space. -/
def gramMat (f : n → H) : Matrix n n ℂ := Matrix.of fun i j => ⟪f i, f j⟫_ℂ

omit [DecidableEq n] in
lemma gram_psd (f : n → H) : (gramMat f).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    ext i j
    exact inner_conj_symm _ _
  · intro x
    let v := ∑ i, x i • f i
    have he : star x ⬝ᵥ gramMat f *ᵥ x = ⟪v,v⟫_ℂ := by
      unfold v
      rw [sum_inner]
      simp only [inner_smul_left, inner_sum, inner_smul_right,
        dotProduct, Matrix.mulVec, gramMat, Matrix.of_apply, Pi.star_apply,
        starRingEnd_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hv : ⟪v,v⟫_ℂ = (↑(‖v‖^2) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K v
    rw [he, hv]
    exact Complex.zero_le_real.mpr (sq_nonneg _)

omit [DecidableEq n] [Fintype n] in
lemma gram_rank_one (f : n → H) (e : H) (hf : ∀ i, ∃ c : ℂ, f i = c • e) :
    ∃ v : n → ℂ, gramMat f = rankOne v ∧ ∀ i, ‖v i‖ = ‖f i‖ := by
  choose c hc using hf
  refine ⟨fun i => conj (c i) * (‖e‖ : ℂ), ?_, ?_⟩
  · ext i j
    simp [gramMat, rankOne, column, Matrix.mul_apply, hc,
      inner_smul_left, inner_smul_right]
    ring
  · intro i
    simp [hc, norm_smul]

/-- Compressed Gram forms suffice for the finite inequalities even when
the complementary space (for W) and the factor space (for D) are infinite. -/
theorem compression_bounds (A X Y : Matrix n n ℂ) (f g : n → H) (d : n → K)
    (hx : X = Aᴴ * A + gramMat f) (hy : Y - A * Aᴴ = gramMat g)
    (hd : X - Y = gramMat d) (e : H) (hf : ∀ i, ∃ c : ℂ, f i = c • e)
    {r R M : ℝ} (hr : 0 < r) (hR : r ≤ R) (hb : ∑ i, ‖f i‖ ^ 2 ≤ M ^ 2) :
    1 ≤ ratio X Y r ∧ ratio X Y r ≤ 1 + M^2 / r^2 ∧
      r^2 * ratio X Y r ≤ R^2 * ratio X Y R := by
  obtain ⟨v, hv, hnorm⟩ := gram_rank_one f e hf
  apply ratio_bounds_norm A X Y v (hx.trans (by rw [hv])) _ _ hr hR
  · simpa only [hnorm] using hb
  · rw [hy]
    exact gram_psd g
  · rw [hd]
    exact gram_psd d


/-- Coordinates of a family F with respect to a finite orthonormal system. -/
def coords (b F : n → H) : Matrix n n ℂ := Matrix.of fun i j => ⟪b i, F j⟫_ℂ

def residual (b F : n → H) (i : n) := F i - ∑ j, coords b F j i • b j

omit [DecidableEq n] in
theorem gram_projection {b : n → H} (hb : Orthonormal ℂ b) (F : n → H) :
    gramMat F = (coords b F)ᴴ * coords b F + gramMat (residual b F) := by
  have hz (i j : n) : ⟪residual b F i, b j⟫_ℂ = 0 := by
    rw [← inner_conj_symm, residual, inner_sub_right, hb.inner_right_fintype]
    simp [coords]
  ext i j
  change ⟪F i,F j⟫_ℂ = ((coords b F)ᴴ * coords b F) i j +
    ⟪residual b F i, residual b F j⟫_ℂ
  have he : ⟪residual b F i, residual b F j⟫_ℂ = ⟪residual b F i, F j⟫_ℂ := by
    change ⟪residual b F i, F j - ∑ k, coords b F k j • b k⟫_ℂ = _
    rw [inner_sub_right, inner_sum]
    simp [inner_smul_right, hz]
  rw [he, residual, inner_sub_left, sum_inner, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, inner_smul_left, starRingEnd_apply, coords,
    Matrix.of_apply]
  abel

/-- F and G represent A bᵢ and A* bᵢ. The only relation needed between
their coordinates is the adjoint identity on this orthonormal system. -/
theorem orthonormal_compression_bounds {b : n → H} (hb : Orthonormal ℂ b)
    (F G : n → H) (d : n → K)
    (hadj : ∀ i j, ⟪b i, G j⟫_ℂ = ⟪F i, b j⟫_ℂ)
    (hd : ∀ i j, ⟪F i, F j⟫_ℂ - ⟪G i, G j⟫_ℂ = ⟪d i, d j⟫_ℂ)
    (e : H) (hf : ∀ i, ∃ c : ℂ, residual b F i = c • e)
    {r R M : ℝ} (hr : 0 < r) (hR : r ≤ R) (hB : ∑ i, ‖residual b F i‖ ^ 2 ≤ M ^ 2) :
    1 ≤ ratio (gramMat F) (gramMat G) r ∧ ratio (gramMat F) (gramMat G) r ≤ 1 + M^2 / r^2 ∧
      r^2 * ratio (gramMat F) (gramMat G) r ≤ R^2 * ratio (gramMat F) (gramMat G) R := by
  have hc : coords b G = (coords b F)ᴴ := by
    ext i j
    change ⟪b i, G j⟫_ℂ = conj ⟪b j, F i⟫_ℂ
    rw [hadj, inner_conj_symm]
  refine compression_bounds (coords b F) _ _ _ (residual b G) d (gram_projection hb F)
    ?_ ?_ e hf hr hR hB
  · rw [gram_projection hb G, hc, conjTranspose_conjTranspose, add_sub_cancel_left]
  · ext i j
    exact hd i j

end Gram
end Hyponormal.Finite
