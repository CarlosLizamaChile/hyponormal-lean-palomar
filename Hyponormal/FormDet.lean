module

public import Hyponormal.Finite
public import Hyponormal.Local
public import Hyponormal.Factor
public import Hyponormal.Correction
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section


/-! # Comparing forms by finite volume ratios

For a finite family f and a positive form A use the matrix I + f* A f.
The identity in this matrix permits redundant, nonorthogonal families.
The bound for two ordered matrices is hereditary under taking principal
sections. This lets one append t x to any family and then let t grow.
-/

open Matrix Filter Topology
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Hyponormal.FormDet
section Matrix
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n] in
lemma north {M : Matrix (m ⊕ n) (m ⊕ n) ℂ} (h : M.PosDef) :
    M.toBlocks₁₁.PosDef := by
  exact h.submatrix Sum.inl_injective

omit [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n] in
lemma south {M : Matrix (m ⊕ n) (m ⊕ n) ℂ} (h : M.PosDef) :
    M.toBlocks₂₂.PosDef := by
  exact h.submatrix Sum.inr_injective

lemma jacobi_aux (A : Matrix m m ℂ) (B : Matrix m n ℂ)
    (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (h : (fromBlocks A B C D).PosDef) (ha : A.PosDef) :
    (fromBlocks A B C D).det * ((fromBlocks A B C D)⁻¹).toBlocks₂₂.det = A.det := by
  let := invertibleOfIsUnitDet _ ha.det_pos.ne'.isUnit
  let := invertibleOfIsUnitDet _ h.det_pos.ne'.isUnit
  let := invertibleOfFromBlocks₁₁Invertible A B C D
  rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq, toBlocks_fromBlocks₂₂,
      det_fromBlocks₁₁, mul_assoc, ← det_mul, mul_invOf_self, det_one, mul_one]

lemma jacobi {M : Matrix (m ⊕ n) (m ⊕ n) ℂ} (h : M.PosDef) :
    M.det * ((M⁻¹).toBlocks₂₂).det = M.toBlocks₁₁.det := by
  have e := jacobi_aux M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂
    (by rwa [fromBlocks_toBlocks]) (north h)
  rwa [fromBlocks_toBlocks] at e

/-- The relative determinant does not increase on a principal section. -/
theorem principal {A B : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (ha : A.PosDef) (hb : B.PosDef) (hd : (A-B).PosSemidef) :
    A.toBlocks₁₁.det * B.det ≤ A.det * B.toBlocks₁₁.det := by
  have h := Finite.inv_antitone hb ha hd
  have hi := Finite.det_mono (south ha.inv)
    (show ((B⁻¹).toBlocks₂₂ - (A⁻¹).toBlocks₂₂).PosSemidef from h.submatrix Sum.inr)
  rw [← jacobi ha, ← jacobi hb, mul_right_comm A.det, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (mul_nonneg ha.det_pos.le hb.det_pos.le)

lemma re_mul_det {X : Matrix m m ℂ} (hx : X.PosDef) (y : ℂ) :
    (X.det * y).re = X.det.re * y.re := by
  have h := (Complex.lt_def.mp hx.det_pos).2
  rw [Complex.mul_re, ← h, Complex.zero_im, zero_mul, sub_zero]

theorem principal_re {A B : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (ha : A.PosDef) (hb : B.PosDef) (hd : (A-B).PosSemidef) :
    A.toBlocks₁₁.det.re * B.det.re ≤ A.det.re * B.toBlocks₁₁.det.re := by
  have h := (Complex.le_def.mp (principal ha hb hd)).1
  rwa [re_mul_det (north ha), re_mul_det ha] at h

end Matrix

open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => (H →L[ℂ] H)
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Matrix of a positive form on a finite family, with a unit regularizer. -/
def G (A : Op) (f : m → H) : Matrix m m ℂ :=
  1 + .of (fun i j => ⟪f i, A (f j)⟫_ℂ)

def ratio (A B : Op) (f : m → H) : ℝ := (G A f).det.re / (G B f).det.re

def volumes (A B : Op) : Set ℝ :=
  {s | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : ι → H), ratio A B f = s}

lemma ratio_mem (A B : Op) (f : m → H) : ratio A B f ∈ volumes A B :=
  ⟨m,inferInstance,inferInstance,f,rfl⟩

variable [CompleteSpace H] {A B : H →L[ℂ] H}

omit [DecidableEq m] in
lemma gram_pos (ha : A.IsPositive) (f : m → H) :
    (Matrix.of (fun i j => ⟪f i, A (f j)⟫_ℂ)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold IsHermitian
    ext i j
    change (starRingEnd ℂ) ⟪f j, A (f i)⟫_ℂ = ⟪f i, A (f j)⟫_ℂ
    have had : adjoint A = A := ha.isSelfAdjoint
    rw [inner_conj_symm, ← adjoint_inner_left A, had]
  · intro x
    let v := ∑ i, x i • f i
    have he : star x ⬝ᵥ Matrix.of (fun i j => ⟪f i, A (f j)⟫_ℂ) *ᵥ x = ⟪v,A v⟫_ℂ := by
      unfold v
      rw [sum_inner, map_sum]
      simp only [inner_smul_left, inner_sum, inner_smul_right, map_smul,
        dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, starRingEnd_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have had : adjoint A = A := ha.isSelfAdjoint
    rw [he, ← adjoint_inner_left A, had]
    obtain ⟨h1,h2⟩ := (isPositive_iff_complex A).mp ha v
    rw [← h1]
    exact Complex.zero_le_real.mpr h2

lemma G_pos (ha : A.IsPositive) (f : m → H) : (G A f).PosDef :=
  PosDef.one.add_posSemidef (gram_pos ha f)

lemma G_diff (hab : (A-B).IsPositive) (f : m → H) :
    (G A f - G B f).PosSemidef := by
  rw [G,G,add_sub_add_left_eq_sub]
  convert gram_pos hab f using 1
  ext i j
  simp [inner_sub_right]

lemma det_pos (ha : A.IsPositive) (f : m → H) : 0 < (G A f).det.re :=
  (Complex.lt_def.mp (G_pos ha f).det_pos).1

lemma pos (ha : A.IsPositive) (hb : B.IsPositive) (f : m → H) : 0 < ratio A B f :=
  div_pos (det_pos ha f) (det_pos hb f)

omit [Fintype m] [Fintype n] [CompleteSpace H] in
lemma upper (f : m → H) (g : n → H) :
    (G A (Sum.elim f g)).toBlocks₁₁ = G A f := by
  ext i j
  simp [G, toBlocks₁₁, Matrix.one_apply]

theorem extend (ha : A.IsPositive) (hb : B.IsPositive) (hab : (A-B).IsPositive)
    (f : m → H) (g : n → H) : ratio A B f ≤ ratio A B (Sum.elim f g) := by
  apply (div_le_div_iff₀ (det_pos hb _) (det_pos hb _)).mpr
  have he := principal_re (G_pos ha (Sum.elim f g)) (G_pos hb _) (G_diff hab _)
  rwa [upper,upper] at he

omit [CompleteSpace H] in
lemma swap (A B : Op) (f : m → H) (g : n → H) :
    ratio A B (Sum.elim f g) = ratio A B (Sum.elim g f) := by
  have e (D : Op) : (G D (Sum.elim f g)).det = (G D (Sum.elim g f)).det := by
    rw [← det_submatrix_equiv_self (Equiv.sumComm m n) (G D (Sum.elim g f))]
    congr 1
    ext i j
    cases i <;> cases j <;> simp [G, Matrix.one_apply]
  rw [ratio,ratio,e,e]

variable {da db : ℝ}

/-- Volume with a larger numerator and the same reference form increases. -/
lemma ratio_mono (hb : B.IsPositive) (hab : (A-B).IsPositive)
    {C : Op} (hc : C.IsPositive) (f : m → H) : ratio B C f ≤ ratio A C f := by
  exact div_le_div_of_nonneg_right
    (Complex.le_def.mp (Finite.det_mono (G_pos hb f) (G_diff hab f))).1 (det_pos hc f).le

lemma volume_ge_one (hb : B.IsPositive) (hab : (A-B).IsPositive)
    (ha : IsLUB (volumes A B) da) : 1 ≤ da := by
  let f : Unit → H := fun _ => 0
  have h := ratio_mono hb hab hb f
  have e : ratio B B f = 1 := div_self (det_pos hb f).ne'
  exact e.symm.le.trans (h.trans (ha.1 (ratio_mem _ _ _)))

/-- Comparison for each finite family, with an arbitrary lower reference C.
The two determinants are compared along one and the same joint enlargement. -/
theorem relative {C : Op} (hc : C.IsPositive) (hbc : (B-C).IsPositive)
    (hab : (A-B).IsPositive) (hda : IsLUB (volumes A C) da)
    (hdb : IsLUB (volumes B C) db) (f : m → H) : ratio A B f * db ≤ da := by
  have hb : B.IsPositive := by simpa using hbc.add hc
  have ha : A.IsPositive := by simpa using hab.add hb
  apply (hdb.mul_left (pos ha hb f).le).2
  rintro _ ⟨_, ⟨n,fn',dn,g,rfl⟩,rfl⟩
  let u := Sum.elim f g
  have h₁ : ratio A B f ≤ ratio A B u := extend ha hb hab _ _
  have h₂ : ratio B C g ≤ ratio B C u := by
    rw [show ratio B C u = ratio B C (Sum.elim g f) from swap _ _ _ _]
    exact extend hb hc hbc _ _
  have eqn : ratio A B u * ratio B C u = ratio A C u := by
    unfold ratio
    exact div_mul_div_cancel₀ (det_pos hb u).ne'
  exact (mul_le_mul h₁ h₂ (pos hb hc g).le (pos ha hb u).le).trans
    (eqn.le.trans (hda.1 (ratio_mem _ _ u)))

omit [CompleteSpace H] in
lemma det_line (A : Op) (x : H) (t : ℝ) :
    (G A (fun _ : Unit => (t : ℂ) • x)).det.re = 1 + t^2 * (⟪x,A x⟫_ℂ).re := by
  rw [det_unique]
  simp only [G, Matrix.add_apply, Matrix.one_apply_eq, of_apply, map_smul, inner_smul_left, inner_smul_right]
  simp [sq,mul_assoc]

/-- Extract the leading coefficient of a quadratic inequality. -/
lemma leading {a b c d : ℝ} (h : ∀ t : ℝ, (1+t^2*a)*d ≤ c*(1+t^2*b)) :
    a*d ≤ c*b := by
  by_contra! hn
  have hg : 0 < a*d - c*b := sub_pos.mpr hn
  let t := (c-d)/(a*d-c*b)+1
  have ht : (t-1)*(a*d-c*b) = c-d := by
    rw [show t - 1 = (c-d)/(a*d-c*b) by dsimp [t]; ring, div_mul_cancel₀ _ hg.ne']
  have he : t - 1 < t^2 := by nlinarith [sq_nonneg (t-1/2)]
  have hh := mul_lt_mul_of_pos_right he hg
  rw [ht] at hh
  linarith only [h t, hh]

/-- Order comparison for the forms on an arbitrary complex Hilbert space.
There is no assumption about the eigenvalues of a relative operator. -/
theorem comparison {C : Op} (hc : C.IsPositive) (hbc : (B-C).IsPositive)
    (hab : (A-B).IsPositive) (hda : IsLUB (volumes A C) da)
    (hdb : IsLUB (volumes B C) db) (x : H) :
    (⟪x,A x⟫_ℂ).re * db ≤ da * (⟪x,B x⟫_ℂ).re := by
  have hb : B.IsPositive := by simpa using hbc.add hc
  apply leading
  intro t
  let f : Unit → H := fun _ => (t : ℂ) • x
  have h := relative hc hbc hab hda hdb f
  rw [ratio,div_mul_eq_mul_div] at h
  have he := (div_le_iff₀ (det_pos hb f)).mp h
  unfold f at he
  rwa [det_line, det_line] at he

/-- The form comparison used in the last step of Lemma 4.2. -/
theorem schur_bound (hb : (B-1).IsPositive) (hab : (A-B).IsPositive)
    (hda : IsLUB (volumes A 1) da) (hdb : IsLUB (volumes B 1) db) {c : ℝ}
    (h : da ≤ c*db) (x : H) : (⟪x,A x⟫_ℂ).re ≤ c * (⟪x,B x⟫_ℂ).re := by
  have hdb' := volume_ge_one isPositive_one hb hdb
  have hB : B.IsPositive := by simpa using hb.add isPositive_one
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hdb')
  rw [mul_right_comm c]
  exact (comparison isPositive_one hb hab hda hdb x).trans
    (mul_le_mul_of_nonneg_right h (hB.re_inner_nonneg_right x))

/-! ## Identification with the supremum over ordinary orthonormal sections -/

def compression (A : Op) (f : m → H) : Matrix m m ℂ :=
  Matrix.of (fun i j => ⟪f i, A (f j)⟫_ℂ)

def sections (A : Op) : Set ℝ :=
  {s | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : ι → H),
    Orthonormal ℂ f ∧ (compression A f).det.re = s}

omit [CompleteSpace H] in
lemma section_mem (A : Op) {f : m → H} (hf : Orthonormal ℂ f) :
    (compression A f).det.re ∈ sections A := ⟨m,inferInstance,inferInstance,f,hf,rfl⟩

omit [CompleteSpace H] [Fintype m] in
lemma compression_one {u : m → H} (hu : Orthonormal ℂ u) : compression 1 u = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact orthonormal_iff_ite.mp hu i j

lemma compression_ge_one (ha : (A-1).IsPositive) {u : m → H} (hu : Orthonormal ℂ u) :
    (compression A u - 1).PosSemidef := by
  rw [← compression_one hu]
  convert gram_pos ha u using 1
  ext i j
  simp [compression,inner_sub_right]

lemma compression_pos (ha : (A-1).IsPositive) {u : m → H} (hu : Orthonormal ℂ u) :
    (compression A u).PosDef := by
  simpa using PosDef.one.add_posSemidef (compression_ge_one ha hu)

lemma compression_det (ha : (A-1).IsPositive) {u : m → H} (hu : Orthonormal ℂ u) :
    1 ≤ (compression A u).det.re := by
  have hh := Finite.det_mono PosDef.one (compression_ge_one ha hu)
  rw [det_one] at hh
  exact (Complex.le_def.mp hh).1

omit [CompleteSpace H] in
lemma deregularize (u : m → H)
    (h : ∀ f : m → H, (G A f).det.re * db ≤ da * (G B f).det.re) :
    (compression A u).det.re * db ≤ da * (compression B u).det.re := by
  let d (t : ℝ) (X : Matrix m m ℂ) := ((↑(t^2) : ℂ) • (1 : Matrix m m ℂ) + X).det.re
  have c (X : Matrix m m ℂ) : Continuous (fun t => d t X) := by
    exact Complex.continuous_re.comp (Continuous.matrix_det
      ((Complex.continuous_ofReal.comp (continuous_id.pow 2)).smul
        (continuous_const (y := (1 : Matrix m m ℂ))) |>.add continuous_const))
  have hlim (X : Matrix m m ℂ) : Tendsto (fun t => d t X) (𝓝[>] 0) (𝓝 X.det.re) := by
    have h0 : d 0 X = X.det.re := by simp [d]
    rw [← h0]
    exact (c X).continuousAt.continuousWithinAt
  refine le_of_tendsto_of_tendsto ((hlim (compression A u)).mul_const db)
    ((hlim (compression B u)).const_mul da) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    let f : m → H := fun i => ((t : ℂ)⁻¹) • u i
    have hh (T : Op) : d t (compression T u) = (t^2)^Fintype.card m * (G T f).det.re := by
      have hg : (↑(t^2) : ℂ) • (1 : Matrix m m ℂ) + compression T u =
          (↑(t^2) : ℂ) • G T f := by
        unfold G
        rw [smul_add, add_right_inj]
        ext i j
        simp only [Matrix.smul_apply, of_apply, compression, f, map_smul, inner_smul_left,
          inner_smul_right, smul_eq_mul, Complex.ofReal_pow, map_inv₀, Complex.conj_ofReal]
        field_simp
      unfold d
      rw [hg,det_smul,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,zero_mul,
        sub_zero,Complex.ofReal_re]
    rw [hh,hh,mul_assoc,mul_left_comm da]
    exact mul_le_mul_of_nonneg_left (h f) (by positivity)

lemma section_le {u : m → H} (hu : Orthonormal ℂ u)
    (hf : da ∈ upperBounds (volumes A 1)) : (compression A u).det.re ≤ da := by
  have he : ∀ f : m → H, (G A f).det.re * 1 ≤ da * (G (1 : Op) f).det.re := by
    intro f
    rw [mul_one]
    exact (div_le_iff₀ (det_pos isPositive_one f)).mp (hf (ratio_mem A 1 f))
  have hv := deregularize u he
  rwa [compression_one hu,det_one,Complex.one_re,mul_one,mul_one] at hv

/-- If Z ≥ I, then the regularized volume of any coordinate family V in
this section is bounded above by the unregularized volume of Z. -/
theorem regularized_bound {Z : Matrix m m ℂ}
    (hz : Z.PosDef) (hl : (Z-1).PosSemidef) (V : Matrix m n ℂ) :
    (1 + Vᴴ * Z * V).det.re ≤ Z.det.re * (1 + Vᴴ * V).det.re := by
  have he : (1 + Vᴴ * Z * V).det = Z.det * (Z⁻¹ + V * Vᴴ).det := by
    rw [Matrix.mul_assoc, det_one_add_mul_comm, ← det_mul, Matrix.mul_add,
        Matrix.mul_nonsing_inv _ hz.det_pos.ne'.isUnit, Matrix.mul_assoc]
  have hd := Finite.inv_antitone PosDef.one hz hl
  rw [show (1 : Matrix m m ℂ)⁻¹ = 1 by exact Matrix.inv_eq_left_inv (Matrix.one_mul _)] at hd
  have hm := Finite.det_mono (hz.inv.add_posSemidef (posSemidef_self_mul_conjTranspose V))
    (show (1 + V * Vᴴ - (Z⁻¹ + V * Vᴴ)).PosSemidef by rw [add_sub_add_right_eq_sub]; exact hd)
  rw [he, re_mul_det hz, det_one_add_mul_comm]
  exact mul_le_mul_of_nonneg_left (Complex.le_def.mp hm).1 (Complex.lt_def.mp hz.det_pos).1.le

omit [CompleteSpace H] [Fintype n] [DecidableEq m] in
lemma expand (T : Op) (u : m → H) (V : Matrix m n ℂ) (f : n → H)
    (he : ∀ j, ∑ i, V i j • u i = f j) :
    G T f = 1 + Vᴴ * compression T u * V := by
  unfold G
  rw [add_right_inj, Matrix.mul_assoc]
  ext j k
  rw [of_apply, ← he j, ← he k, map_sum, sum_inner]
  simp only [Matrix.mul_apply, conjTranspose_apply, compression, of_apply, inner_smul_left,
    inner_sum, inner_smul_right, map_smul, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

omit [CompleteSpace H] [DecidableEq n] in
lemma coord (f : n → H) :
    ∃ (p : ℕ) (u : Fin p → H) (V : Matrix (Fin p) n ℂ), Orthonormal ℂ u ∧
      ∀ j, ∑ i, V i j • u i = f j := by
  let E := Submodule.span ℂ (Set.range f)
  let : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let b := stdOrthonormalBasis ℂ E
  let F : n → E := fun j => ⟨f j,Submodule.subset_span (Set.mem_range_self j)⟩
  refine ⟨_,fun i => (b i : H),Matrix.of fun i j => b.repr (F j) i,?_,?_⟩
  · apply orthonormal_iff_ite.mpr
    intro i j
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · intro j
    have hh := congrArg (fun z : E => (z : H)) (b.sum_repr (F j))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hh
    exact hh

lemma family_le (ha : (A-1).IsPositive) (hf : da ∈ upperBounds (sections A)) (f : n → H) :
    ratio A 1 f ≤ da := by
  obtain ⟨p,u,V,hu,he⟩ := coord f
  refine (div_le_iff₀ (det_pos isPositive_one f)).mpr ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf (section_mem A hu))
    (det_pos isPositive_one f).le)
  rw [expand A u V f he, expand 1 u V f he, compression_one hu, Matrix.mul_one]
  exact regularized_bound (compression_pos ha hu) (compression_ge_one ha hu) V

/-- Ordinary compressions and regularized families give the same upper bounds. -/
lemma upper_iff (ha : (A-1).IsPositive) :
    da ∈ upperBounds (sections A) ↔ da ∈ upperBounds (volumes A 1) := by
  constructor
  · rintro h _ ⟨n,fn',dn,f,rfl⟩
    exact family_le ha h f
  · rintro h _ ⟨m,fm,dm,u,hu,rfl⟩
    exact section_le hu h

theorem sections_iff (ha : (A-1).IsPositive) :
    IsLUB (sections A) da ↔ IsLUB (volumes A 1) da :=
  ⟨fun h => ⟨(upper_iff ha).mp h.1, fun _ h' => h.2 ((upper_iff ha).mpr h')⟩,
    fun h => ⟨(upper_iff ha).mpr h.1, fun _ h' => h.2 ((upper_iff ha).mp h')⟩⟩

/-- Schur comparison purely in terms of ordinary orthonormal compression
determinants, with neither an eigenvalue product nor a relative spectrum. -/
theorem compression_comparison (hb : (B-1).IsPositive) (hab : (A-B).IsPositive)
    (hda : IsLUB (sections A) da) (hdb : IsLUB (sections B) db) {c : ℝ}
    (h : da ≤ c*db) (x : H) : (⟪x,A x⟫_ℂ).re ≤ c * (⟪x,B x⟫_ℂ).re := by
  have ha : (A-1).IsPositive := by simpa using hab.add hb
  exact schur_bound hb hab ((sections_iff ha).mp hda) ((sections_iff hb).mp hdb) h x

/-- A uniform bound for every finite family, with no independence condition. -/
theorem relative_sections (hb : (B-1).IsPositive) (hab : (A-B).IsPositive)
    (hda : IsLUB (sections A) da) (hdb : IsLUB (sections B) db) (f : m → H) :
    (compression A f).det.re * db ≤ da * (compression B f).det.re := by
  have ha : (A-1).IsPositive := by simpa using hab.add hb
  have hB : B.IsPositive := by simpa using hb.add isPositive_one
  apply deregularize
  intro g
  have hh := relative isPositive_one hb hab ((sections_iff ha).mp hda) ((sections_iff hb).mp hdb) g
  rw [ratio,div_mul_eq_mul_div] at hh
  exact (div_le_iff₀ (det_pos hB g)).mp hh

/-- The diagonal entry of the form. -/
def j (A : Op) (e : H) : ℝ := (⟪e,A e⟫_ℂ).re

/-- Schur complement as a quadratic form. On the perpendicular of e
this is precisely the form K used in the manuscript. -/
def K (A : Op) (e x : H) : ℝ :=
  j A x - ‖⟪e,A x⟫_ℂ‖^2 / j A e

lemma diagonal (ha : A.IsPositive) (x : H) : ⟪x,A x⟫_ℂ = (j A x : ℂ) := by
  have had : adjoint A = A := ha.isSelfAdjoint
  unfold j
  rw [← adjoint_inner_left A,had]
  exact ((isPositive_iff_complex A).mp ha x).1.symm

omit [CompleteSpace H] in
lemma j_mono (hab : (A-B).IsPositive) (x : H) : j B x ≤ j A x := by
  have h : 0 ≤ (⟪x,(A-B) x⟫_ℂ).re := hab.re_inner_nonneg_right x
  rw [_root_.sub_apply,inner_sub_right,Complex.sub_re,sub_nonneg] at h
  exact h

omit [CompleteSpace H] in
lemma j_pos (ha : (A-1).IsPositive) {e : H} (he : e ≠ 0) : 0 < j A e := by
  apply lt_of_lt_of_le _ (j_mono ha _)
  rw [j,one_apply_eq_self,inner_self_eq_norm_sq_to_K]
  change 0 < ((‖e‖ : ℂ)^2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr he)

lemma pair_det (ha : A.IsPositive) {e : H} (he : 0 < j A e) (x : H) :
    (compression A ![e,x]).det.re = j A e * K A e x := by
  have had : adjoint A = A := ha.isSelfAdjoint
  have h : ⟪x,A e⟫_ℂ = (starRingEnd ℂ) ⟪e,A x⟫_ℂ := by
    rw [inner_conj_symm, ← adjoint_inner_left A, had]
  rw [Matrix.det_fin_two]
  change (⟪e,A e⟫_ℂ * ⟪x,A x⟫_ℂ - ⟪e,A x⟫_ℂ * ⟪x,A e⟫_ℂ).re = _
  rw [diagonal ha e, diagonal ha x,h,mul_comm ⟪e,A x⟫_ℂ,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_re,K]
  field_simp

def coeff (A : Op) (e x : H) := ⟪e,A x⟫_ℂ / (j A e : ℂ)

def residual (A : Op) (e x : H) := x - coeff A e x • e

lemma orth (ha : A.IsPositive) {e : H} (he : 0 < j A e) (x : H) :
    ⟪e,A (residual A e x)⟫_ℂ = 0 := by
  rw [residual,map_sub,map_smul,inner_sub_right,inner_smul_right,diagonal ha e,coeff,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr he.ne'),sub_self]

lemma attained (ha : A.IsPositive) {e : H} (he : 0 < j A e) (x : H) :
    j A (residual A e x) = K A e x := by
  have had : adjoint A = A := ha.isSelfAdjoint
  have h : ⟪x,A e⟫_ℂ = (starRingEnd ℂ) ⟪e,A x⟫_ℂ := by
    rw [inner_conj_symm, ← adjoint_inner_left A, had]
  have h' : ⟪residual A e x,A (residual A e x)⟫_ℂ = ⟪x,A (residual A e x)⟫_ℂ := by
    conv_lhs => lhs; rw [residual]
    rw [inner_sub_left,inner_smul_left,orth ha he,mul_zero,sub_zero]
  rw [j,h',residual,map_sub,map_smul,inner_sub_right,inner_smul_right,h,coeff,div_mul_eq_mul_div,
    mul_comm ⟪e,A x⟫_ℂ,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_div,Complex.sub_re,Complex.ofReal_re]
  rfl

lemma minimum (ha : A.IsPositive) {e : H} (he : 0 < j A e) (x : H) (z : ℂ) :
    K A e x ≤ j A (x - z • e) := by
  let v := residual A e x
  let y := (coeff A e x - z) • e
  have hy : ⟪y,A v⟫_ℂ = 0 := by
    unfold y v
    rw [inner_smul_left,orth ha he,mul_zero]
  have hz : ⟪v,A y⟫_ℂ = 0 := by
    have had : adjoint A = A := ha.isSelfAdjoint
    rw [← adjoint_inner_left A,had,← inner_conj_symm,hy,map_zero]
  have heq : x - z • e = v + y := by
    dsimp [v,y,residual]
    rw [sub_smul]
    abel
  rw [heq, ← attained ha he, j,j,map_add,inner_add_left,inner_add_right,inner_add_right,
      hz,hy,zero_add,add_zero,Complex.add_re]
  exact le_add_of_nonneg_right (ha.re_inner_nonneg_right y)

lemma K_mono (hb : (B-1).IsPositive) (hab : (A-B).IsPositive) {e : H} (he : e ≠ 0)
    (x : H) : K B e x ≤ K A e x := by
  have hB : B.IsPositive := by simpa using hb.add isPositive_one
  have hA : A.IsPositive := by simpa using hab.add hB
  have hp := j_pos hb he
  rw [← attained hA (hp.trans_le (j_mono hab e))]
  exact (minimum hB hp x (coeff A e x)).trans (j_mono hab _)

lemma det_ge_one (ha : (A-1).IsPositive) (hda : IsLUB (sections A) da) :
    1 ≤ da :=
  volume_ge_one isPositive_one ha ((sections_iff ha).mp hda)

/-- The last two inequalities in Lemma 4.2 via one- and two-vector sections of J.
Only the volumes of J itself enter, and no determinant of a Schur
complement or product decomposition of a relative operator is required. -/
theorem two_radii (hb : (B-1).IsPositive) (hab : (A-B).IsPositive)
    (hda : IsLUB (sections A) da) (hdb : IsLUB (sections B) db)
    {e : H} (he : e ≠ 0) {r R : ℝ} (hr : 0 < r)
    (htwo : r^2 * da ≤ R^2 * db) :
    (0 ≤ (Real.log da - Real.log (j A e)) - (Real.log db - Real.log (j B e)) ∧
      (Real.log da - Real.log (j A e)) - (Real.log db - Real.log (j B e)) ≤
        Real.log ((R^2 * j B e) / (r^2 * j A e))) ∧
    ∀ x : H, K B e x ≤ K A e x ∧ K A e x ≤ ((R^2 * j B e) / (r^2 * j A e)) * K B e x := by
  have ha : (A-1).IsPositive := by simpa using hab.add hb
  have hB : B.IsPositive := by simpa using hb.add isPositive_one
  have hA : A.IsPositive := by simpa using hab.add hB
  have hjA := j_pos ha he
  have hjB := j_pos hb he
  have hdA := zero_lt_one.trans_le (det_ge_one ha hda)
  have hdB := zero_lt_one.trans_le (det_ge_one hb hdb)
  have ub : (da / j A e) / (db / j B e) ≤ (R^2 * j B e) / (r^2 * j A e) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = r^2 * da := by field_simp
      _ ≤ R^2 * db := htwo
      _ = _ := by field_simp
  constructor
  · have he' : 1 ≤ (da / j A e) / (db / j B e) := by
      rw [one_le_div (by positivity),div_le_div_iff₀ hjB hjA,mul_comm db]
      exact comparison isPositive_one hb hab ((sections_iff ha).mp hda) ((sections_iff hb).mp hdb) e
    rw [← Real.log_div hdA.ne' hjA.ne',← Real.log_div hdB.ne' hjB.ne',
      ← Real.log_div (by positivity) (by positivity)]
    exact ⟨Real.log_nonneg he',Real.log_le_log (by positivity) ub⟩
  · intro x
    refine ⟨K_mono hb hab he x,?_⟩
    have h0 : 0 ≤ K B e x := by
      rw [← attained hB hjB]
      exact hB.re_inner_nonneg_right _
    apply le_trans _ (mul_le_mul_of_nonneg_right ub h0)
    have h := relative_sections hb hab hda hdb ![e,x]
    rw [pair_det hA hjA,pair_det hB hjB] at h
    field_simp
    linarith only [h]

/-! ## The actual Hilbert space resolvent family -/

open Correction
attribute [local instance] InnerProductSpace.complexToReal
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable (P : H →L[ℂ] H) (D : F →L[ℂ] H) {r R : ℝ}

def det (T : Op) : ℝ := sSup (sections T)
def k (T : Op) (e : H) : ℝ := Real.log (det T) - Real.log (j T e)

omit [CompleteSpace H] in
lemma sections_nonempty (T : Op) : (sections T).Nonempty := by
  let f : Fin 0 → H := fun _ => 0
  have h : Orthonormal ℂ f := orthonormal_iff_ite.mpr (by intro i; exact Fin.elim0 i)
  exact ⟨_,section_mem T h⟩

omit [CompleteSpace H] in
lemma det_lub {T : Op} (h : BddAbove (sections T)) : IsLUB (sections T) (det T) :=
  isLUB_csSup (sections_nonempty T) h

def energy (t : ℝ) (x : H) := ‖P x‖^2 + t^2*‖x‖^2

lemma energy_eq (t : ℝ) (x : H) : ⟪normalOp P t x,x⟫_ℝ = energy P t x := by
  rw [normal_pair,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rfl

lemma res_inner (hr : 0 < r) (x : H) :
    ⟪resolvent P hr x,x⟫_ℂ = (energy P r (resolvent P hr x) : ℂ) := by
  let u := resolvent P hr x
  have h : ⟪u,normalOp P r u⟫_ℂ = (energy P r u : ℂ) := by
    rw [normalOp_apply,inner_add_right,adjoint_inner_right,← Complex.coe_smul (r^2) u,inner_smul_right,
      inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,energy]
    simp [Complex.ofReal_pow]
  unfold u at h
  rwa [normal_resolvent] at h

lemma res_variational (hr : 0 < r) (x y : H) :
    2 * ⟪x,y⟫_ℝ - energy P r y ≤ energy P r (resolvent P hr x) := by
  let u := resolvent P hr x
  have h : 0 ≤ ⟪normalOp P r (u-y),u-y⟫_ℝ := by rw [energy_eq,energy]; positivity
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,energy_eq,energy_eq,
    normal_symm P r y u,real_inner_comm y, show normalOp P r u = x from normal_resolvent P hr x] at h
  change 2 * ⟪x,y⟫_ℝ - energy P r y ≤ energy P r u
  rw [real_inner_comm y x]
  linarith

lemma res_mono (hr : 0 < r) (hR : 0 < R) (hle : r ≤ R) (x : H) :
    energy P R (resolvent P hR x) ≤ energy P r (resolvent P hr x) := by
  have h := res_variational P hr x (resolvent P hR x)
  have he := energy_eq P R (resolvent P hR x)
  rw [normal_resolvent] at he
  rw [he] at h
  have hm (u : H) : energy P r u ≤ energy P R u :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hr.le hle _) (sq_nonneg _))
  linarith only [h, hm (resolvent P hR x)]

lemma J_inner (hr : 0 < r) (x : F) :
    ⟪J P D hr x,x⟫_ℂ = (‖x‖^2 + energy (adjoint P) r (resolvent (adjoint P) hr (D x)) : ℝ) := by
  rw [J_apply,inner_add_left,adjoint_inner_left,res_inner,inner_self_eq_norm_sq_to_K]
  simp

theorem J_ge_one (hr : 0 < r) : (J P D hr - 1).IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  have hx : ⟪x,x⟫_ℂ = (↑(‖x‖^2) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K x
  rw [_root_.sub_apply,one_apply_eq_self,inner_sub_left,
    J_inner,hx,← Complex.ofReal_sub,add_sub_cancel_left]
  exact ⟨rfl,show 0 ≤ energy (adjoint P) r (resolvent (adjoint P) hr (D x)) from
    by unfold energy; positivity⟩

theorem J_mono (hr : 0 < r) (hR : 0 < R) (hle : r ≤ R) :
    (J P D hr - J P D hR).IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  rw [_root_.sub_apply,inner_sub_left,J_inner,J_inner,
    ← Complex.ofReal_sub,add_sub_add_left_eq_sub]
  exact ⟨rfl,sub_nonneg.mpr (res_mono (adjoint P) hr hR hle (D x))⟩

lemma b_eq_j (hr : 0 < r) {e : F} (he : ‖e‖ = 1) :
    b P hr (D e) = r^2 * j (J P D hr) e := by
  rw [b_eq P D hr e he, real_inner_comm, real_inner_eq_re_inner ℂ]
  rfl

/-- Lemma 4.2, second line. The determinant here is the supremum of
ordinary orthonormal compression determinants. -/
theorem J_two_radii {e : F} (he : ‖e‖ = 1)
    (hr : 0 < r) (hR : 0 < R) (hle : r ≤ R)
    (hbr : BddAbove (sections (J P D hr))) (hbR : BddAbove (sections (J P D hR)))
    (htwo : r^2 * det (J P D hr) ≤ R^2 * det (J P D hR)) :
    (0 ≤ k (J P D hr) e - k (J P D hR) e ∧
      k (J P D hr) e - k (J P D hR) e ≤ Real.log (b P hR (D e) / b P hr (D e))) ∧
    ∀ x : F, K (J P D hR) e x ≤ K (J P D hr) e x ∧
      K (J P D hr) e x ≤ (b P hR (D e) / b P hr (D e)) * K (J P D hR) e x := by
  have hn : e ≠ 0 := by intro h; rw [h,norm_zero] at he; exact zero_ne_one he
  rw [b_eq_j P D hR he,b_eq_j P D hr he]
  exact two_radii (J_ge_one P D hR) (J_mono P D hr hR hle)
    (det_lub hbr) (det_lub hbR) hn hr htwo

lemma det_trace {Y : Matrix m m ℂ} (hy : Y.PosDef) :
    Y.det.re ≤ Real.exp (∑ i, ((Y i i).re - 1)) := by
  let U : Matrix m m ℂ := hy.1.eigenvectorUnitary
  let d : m → ℂ := RCLike.ofReal ∘ hy.1.eigenvalues
  have tr : Y.trace = ∑ i, d i := by
    have hd : Y = U * Matrix.diagonal d * star U := hy.1.spectral_theorem
    have hu : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hy.1.eigenvectorUnitary.2
    calc
      _ = (U * Matrix.diagonal d * star U).trace := congrArg Matrix.trace hd
      _ = _ := by rw [trace_mul_cycle,hu,Matrix.one_mul, trace_diagonal]
  have tr' : ∑ i, (Y i i).re = ∑ i, hy.1.eigenvalues i := by
    have h := congrArg Complex.re tr
    rw [Matrix.trace,Complex.re_sum,Complex.re_sum] at h
    exact h
  have hdet : Y.det = (↑(∏ i, hy.1.eigenvalues i) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact hy.1.det_eq_prod_eigenvalues
  rw [hdet,Complex.ofReal_re,Finset.sum_sub_distrib,tr',← Finset.sum_sub_distrib,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => (hy.eigenvalues_pos i).le)
  intro i _
  simpa using Real.add_one_le_exp (hy.1.eigenvalues i - 1)

lemma energy_bound (hr : 0 < r) {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ x, β * ‖x‖ ≤ ‖P x‖) (x : H) :
    energy P r (resolvent P hr x) ≤ ‖x‖^2 / (β^2+r^2) := by
  let y := resolvent P hr x
  have hy : (β^2 + r^2)*‖y‖^2 ≤ energy P r y := by
    rw [add_mul,energy,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (by positivity) (h y) _) le_rfl
  have he := energy_eq P r y
  rw [show normalOp P r y = x from normal_resolvent P hr x] at he
  have he' : energy P r y ≤ ‖x‖ * ‖y‖ := he.ge.trans (real_inner_le_norm _ _)
  by_cases hz : y = 0
  · change energy P r y ≤ _
    simp only [hz,energy,map_zero,norm_zero, zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    positivity
  have hv : (β^2+r^2) * ‖y‖ ≤ ‖x‖ := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    rw [mul_assoc,← sq]
    exact hy.trans he'
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_right he' (by positivity))
  rw [mul_assoc,mul_comm ‖y‖,sq ‖x‖]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

/-- A bound on the squared Hilbert--Schmidt norm via all finite orthonormal systems. -/
def HSBdd (L : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → F), Orthonormal ℂ f → ∑ i, ‖D (f i)‖^2 ≤ L

lemma det_section_bound (hr : 0 < r) {β L : ℝ} (hβ : 0 ≤ β)
    (h : ∀ x, β * ‖x‖ ≤ ‖adjoint P x‖) (hd : HSBdd D L) :
    Real.exp (L/(β^2 + r^2)) ∈ upperBounds (sections (J P D hr)) := by
  rintro _ ⟨ι,fi,di,f,hf,rfl⟩
  apply (det_trace (compression_pos (J_ge_one P D hr) hf)).trans
  apply Real.exp_le_exp.mpr
  refine le_trans ?_ (div_le_div_of_nonneg_right (hd f hf) (by positivity : 0 ≤ β^2+r^2))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hp : (J P D hr).IsPositive := by simpa using (J_ge_one P D hr).add isPositive_one
  have had : adjoint (J P D hr) = J P D hr := hp.isSelfAdjoint
  change (⟪f i,J P D hr (f i)⟫_ℂ).re - 1 ≤ _
  rw [← adjoint_inner_left,had,J_inner, Complex.ofReal_re,hf.1 i,one_pow,add_sub_cancel_left]
  exact energy_bound _ hr hβ h (D (f i))

theorem J_bounded (hr : 0 < r) {L : ℝ} (hd : HSBdd D L) :
    BddAbove (sections (J P D hr)) :=
  ⟨_,det_section_bound P D hr le_rfl (by intro x; rw [zero_mul]; exact norm_nonneg _) hd⟩

theorem J_trace (hr : 0 < r) {β L : ℝ} (hβ : 0 ≤ β)
    (h : ∀ x, β * ‖x‖ ≤ ‖adjoint P x‖) (hd : HSBdd D L) :
    0 ≤ Real.log (det (J P D hr)) ∧ Real.log (det (J P D hr)) ≤ L/(β^2 + r^2) := by
  have hdet := det_lub (J_bounded P D hr hd)
  have h1 := det_ge_one (J_ge_one P D hr) hdet
  exact ⟨Real.log_nonneg h1,(Real.log_le_iff_le_exp (zero_lt_one.trans_le h1)).mpr
    (hdet.2 (det_section_bound P D hr hβ h hd))⟩

theorem J_decay (T : H →L[ℂ] H) (a : ℂ) (hr : 0 < r) {L : ℝ} (hd : HSBdd D L) :
    0 ≤ Real.log (det (J (Hyponormal.A T a) D hr)) ∧
    Real.log (det (J (Hyponormal.A T a) D hr)) ≤ L / ((max (‖a‖ - ‖T‖) 0)^2 + r^2) := by
  apply J_trace _ D hr (le_max_right _ _) _ hd
  intro x
  rw [Hyponormal.A_adjoint_apply]
  rcases max_choice (‖a‖ - ‖T‖) 0 with hh | hh
  · rw [hh,sub_mul]
    have he := norm_sub_norm_le ((starRingEnd ℂ) a • x) (adjoint T x)
    rw [norm_smul, RCLike.norm_conj] at he
    have hh' := (adjoint T).le_opNorm x
    rw [ContinuousLinearMap.adjoint.norm_map] at hh'
    exact (sub_le_sub_left hh' _).trans he
  · rw [hh,zero_mul]
    exact norm_nonneg _

theorem rational_HS {T : H →L[ℂ] H} (ht : IsHyponormal T) (hc : RationallyCyclic T) :
    ∃ W : H →L[ℂ] H, commutator T = W * adjoint W ∧ HSBdd W (‖T‖^2) := by
  obtain ⟨W,hW,hW'⟩ := commutator_factor ht
  refine ⟨W,hW,?_⟩
  intro ι _ f hf
  exact factor_estimate hc W hW' hf

lemma entry_le_det {e : F} (he : ‖e‖ = 1)
    (hr : 0 < r) (hb : BddAbove (sections (J P D hr))) :
    j (J P D hr) e ≤ det (J P D hr) := by
  let f : Unit → F := fun _ => e
  have h : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    intro i l
    rw [ite_eq_left (Subsingleton.elim _ _)]
    unfold f
    rw [inner_self_eq_norm_sq_to_K,he]
    simp
  have h' := (det_lub hb).1 (section_mem (J P D hr) h)
  rw [det_unique] at h'
  exact h'

/-- The pointwise bounds for U in Lemma 4.1, deduced from the growth condition
on the supremum of ordinary sections of J. -/
theorem U_bounds {e : F} (he : ‖e‖ = 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hb : BddAbove (sections (J P D hr))) {L : ℝ}
    (h : det (J P D hr) ≤ 1 + L/r^2) :
    -Real.log (1+L) ≤ -Real.log (b P hr (D e)) ∧
    -Real.log (b P hr (D e)) ≤ Real.log (1/r^2) := by
  have bp := b_pos P hr (D e)
  have h1 : b P hr (D e) ≤ 1 + L := by
    rw [b_eq_j P D hr he]
    refine le_trans (mul_le_mul_of_nonneg_left ((entry_le_det P D he hr hb).trans h)
      (sq_nonneg r)) ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity : r^2 ≠ 0)]
    exact add_le_add (by nlinarith) le_rfl
  have h2 : r^2 ≤ b P hr (D e) := le_add_of_nonneg_right (sq_nonneg _)
  rw [one_div,Real.log_inv]
  exact ⟨neg_le_neg (Real.log_le_log bp h1),neg_le_neg (Real.log_le_log (by positivity) h2)⟩

end Hyponormal.FormDet
