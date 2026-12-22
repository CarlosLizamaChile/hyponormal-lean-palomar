module

public import Hyponormal.FormDet
public import Hyponormal.LocalTree
public import Hyponormal.Schur
public import Hyponormal.SlowSet
public import Hyponormal.Rectangular

@[expose] public section


noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.SchurLink
open Correction FormDet Selection.Stopping
attribute [local instance] InnerProductSpace.complexToReal
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
local notation "Op" => (F →L[ℂ] F)
variable (T : H →L[ℂ] H) (D : F →L[ℂ] H) (e : F) (E : Set ℂ) (N : ℕ)

/-!
# Proposition 6.1 in the original defect Hilbert space

Use redundant coordinates (z,u) ↦ z • e + u on ℂ × F. The Schur
complement on all of F is semidefinite with kernel the line of e.
This is permitted in Schur.Data. Its limiting vector is the full dual
field, without choosing coordinates or a basis for the complement.
-/

def KComparison (T : H →L[ℂ] H) (D : F →L[ℂ] H) (e : F) (E : Set ℂ) (N : ℕ) : Prop :=
  ∀ a ∈ E, ∀ i ≥ N, ∀ m ≥ i, ∀ x : F,
    K (J (A T a) D (rad_pos i)) e x ≤ K (J (A T a) D (rad_pos m)) e x ∧
    K (J (A T a) D (rad_pos m)) e x ≤ weight T (D e) i a / weight T (D e) m a *
      K (J (A T a) D (rad_pos i)) e x

/-- The comparison used below follows from the determinant inequality on
dyadic radii and the finite Hilbert--Schmidt bound. -/
theorem of_two_radii (he : ‖e‖ = 1) {L : ℝ} (hd : HSBdd D L)
    (htwo : ∀ a ∈ E, ∀ i ≥ N, ∀ m ≥ i,
      rad m ^ 2 * FormDet.det (J (A T a) D (rad_pos m)) ≤
      rad i ^ 2 * FormDet.det (J (A T a) D (rad_pos i))) :
    KComparison T D e E N := by
  intro a ha i hi m hm x
  rw [Oscillation.weight_eq_b,Oscillation.weight_eq_b]
  exact (J_two_radii (A T a) D he (rad_pos m) (rad_pos i) (rad_anti hm)
    (J_bounded _ D _ hd) (J_bounded _ D _ hd) (htwo a ha i hi m hm)).2 x

omit [CompleteSpace F] in
lemma j_real (B : Op) (v : F) : j B v = ⟪B v,v⟫_ℝ := by
  rw [real_inner_comm, real_inner_eq_re_inner ℂ]
  rfl

def alpha (B : Op) (e : F) := ((j B e : ℂ)⁻¹) • B e

lemma alpha_inner {B : Op} (hB : B.IsPositive) (u : F) :
    ⟪alpha B e,u⟫_ℂ = coeff B e u := by
  have h : adjoint B = B := hB.isSelfAdjoint
  rw [alpha,inner_smul_left,← adjoint_inner_right B,h,map_inv₀,
    Complex.conj_ofReal,coeff,div_eq_inv_mul]

lemma alpha_unit {B : Op} (hB : B.IsPositive) (hp : 0 < j B e) :
    ⟪e,alpha B e⟫_ℂ = 1 := by
  rw [alpha,inner_smul_right,diagonal hB,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

lemma complete_square {B : Op} (hB : B.IsPositive) (hp : 0 < j B e) (z : ℂ) (u : F) :
    Schur.form (j B e) (K B e u) (alpha B e) z u = j B (z • e + u) := by
  let v := FormDet.residual B e u
  let c := z + coeff B e u
  have hd : z • e + u = c • e + v := by
    dsimp only [v,c,FormDet.residual]
    rw [add_smul]
    abel
  have ho : ⟪e,B v⟫_ℂ = 0 := orth hB hp u
  have ho' : ⟪v,B e⟫_ℂ = 0 := by
    have h : adjoint B = B := hB.isSelfAdjoint
    rw [← adjoint_inner_left B,h,←inner_conj_symm,ho,map_zero]
  rw [Schur.form,alpha_inner e hB,hd,← attained hB hp]
  change j B e * ‖c‖^2 + j B v = j B (c • e + v)
  conv_rhs =>
    rw [j,map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      inner_smul_left,inner_smul_right,inner_smul_right,inner_smul_left,ho,ho',
      mul_zero,mul_zero,zero_add,add_zero,diagonal hB,← mul_assoc,
      ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul,Complex.add_re,Complex.ofReal_re]
  rw [mul_comm]
  rfl

omit [CompleteSpace F] in
lemma j_ge_one {B : Op} (hB : (B - 1).IsPositive) (he : ‖e‖ = 1) : 1 ≤ j B e := by
  refine le_trans ?_ (j_mono hB e)
  rw [j_real, one_apply_eq_self,real_inner_self_eq_norm_sq,he,one_pow]

lemma J_positive (a : ℂ) (i : ℕ) : (J (A T a) D (rad_pos i)).IsPositive := by
  simpa only [sub_add_cancel] using
    (J_ge_one (A T a) D (rad_pos i)).add ContinuousLinearMap.isPositive_one

lemma J_continuous (i : ℕ) : Continuous (fun a : ℂ => J (A T a) D (rad_pos i)) := by
  have hA : Continuous (fun a : ℂ => A T a) := by
    simp only [A,Algebra.algebraMap_eq_smul_one]
    exact (continuous_id.smul continuous_const).sub continuous_const
  have hR := (continuous_resolvent (H := H) (rad_pos i)).comp (adjoint.continuous.comp hA)
  exact continuous_const.add (continuous_const.clm_comp (hR.clm_comp continuous_const))

lemma alpha_continuous (he : ‖e‖ = 1) (i : ℕ) :
    Continuous (fun a : ℂ => alpha (J (A T a) D (rad_pos i)) e) := by
  have hB := (J_continuous T D i).clm_apply (continuous_const (y := e))
  have hj : Continuous (fun a : ℂ => j (J (A T a) D (rad_pos i)) e) :=
    Complex.continuous_re.comp (continuous_const.inner (𝕜 := ℂ) hB)
  exact ((Complex.continuous_ofReal.comp hj).inv₀ fun a =>
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le
      (j_ge_one e (J_ge_one _ D (rad_pos i)) he)).ne').smul hB

lemma spectral (a : ℂ) (i : ℕ) (x : F) :
    j (J (A T a) D (rad_pos (i+1))) x ≤ 4 * j (J (A T a) D (rad_pos i)) x := by
  have h : ‖a - a‖^2 + (rad (i+1) - rad i)^2 ≤ (1/2 * rad i)^2 := by
    rw [sub_self,norm_zero,rad_step]
    exact le_of_eq (by ring)
  have hh := (Oscillation.J_bounds T D (rad_pos i) (rad_pos (i+1))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h x).1
  rw [j_real,j_real]
  linarith only [hh]

lemma scalar_weight (he : ‖e‖ = 1) (a : ℂ) (i : ℕ) :
    weight T (D e) i a = rad i ^ 2 * j (J (A T a) D (rad_pos i)) e := by
  rw [Oscillation.weight_eq_b,b_eq_j _ _ _ he]

lemma J_step (he : ‖e‖ = 1) (hs : Plane.Slow T (D e) E N (1/1000))
    (a : E) (i : ℕ) (hi : N ≤ i) :
    4 * Real.exp (-(1/1000)) * j (J (A T a) D (rad_pos i)) e ≤
      j (J (A T a) D (rad_pos (i+1))) e := by
  have h := hs _ a.property i hi
  rw [scalar_weight _ _ _ he,scalar_weight _ _ _ he] at h
  have hsq : rad (i+1)^2 = rad i ^ 2 / 4 := by rw [rad_step];ring
  rw [hsq] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (rad_pos i))
  linarith only [h]

lemma K_nonneg (he : ‖e‖ = 1) (a : ℂ) (i : ℕ) (x : F) :
    0 ≤ K (J (A T a) D (rad_pos i)) e x := by
  have hp := J_positive T D a i
  have he' := zero_lt_one.trans_le (j_ge_one e (J_ge_one (A T a) D (rad_pos i)) he)
  rw [← attained hp he']
  exact hp.re_inner_nonneg_right _

lemma K_step (he : ‖e‖ = 1) (hs : Plane.Slow T (D e) E N (1/1000))
    (hK : KComparison T D e E N) (a : E) (i : ℕ) (hi : N ≤ i) (x : F) :
    K (J (A T a) D (rad_pos (i+1))) e x ≤
      Real.exp (1/1000) * K (J (A T a) D (rad_pos i)) e x := by
  apply le_trans (hK a a.property i hi _ (Nat.le_succ i) x).2
  apply mul_le_mul_of_nonneg_right _ (K_nonneg T D e he a i x)
  rw [div_le_iff₀ (weight_pos _ _ _ _)]
  have hh := hs a a.property i hi
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  exact hh

lemma initial (he : ‖e‖ = 1) (hE : IsCompact E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : E, ∀ u : F,
      K (J (A T a) D (rad_pos N)) e u ≤
       j (J (A T a) D (rad_pos N)) e * (C * ‖u‖)^2 := by
  obtain ⟨B,hB⟩ := hE.exists_bound_of_continuousOn (J_continuous T D N).continuousOn
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_⟩
  intro a u
  have hBA := hB a a.property
  have hb := (norm_nonneg _).trans hBA
  have h1 := j_ge_one e (J_ge_one (A T a) D (rad_pos N)) he
  have hp := zero_lt_one.trans_le h1
  apply le_trans (FormDet.minimum (J_positive T D a N) hp u 0)
  rw [zero_smul,sub_zero,mul_pow,Real.sq_sqrt hb]
  refine le_trans ?_ (le_mul_of_one_le_left (mul_nonneg hb (sq_nonneg _)) h1)
  let B₀ := J (A T a) D (rad_pos N)
  calc
    j B₀ u ≤ ‖⟪u,B₀ u⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖u‖ * ‖B₀ u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (B * ‖u‖) :=
      mul_le_mul_of_nonneg_left (B₀.le_of_opNorm_le hBA _) (norm_nonneg _)
    _ = _ := by ring

/-- The initial radius has index N. All the hypotheses of the underlying
uniform convergence argument are deduced here from the scalar and Schur
bounds for the actual operators. -/
def data (he : ‖e‖ = 1) (hE : IsCompact E)
    (hs : Plane.Slow T (D e) E N (1/1000)) (hK : KComparison T D e E N) :
    Schur.Data E F where
  ε := 1/1000
  eps_nonneg := by norm_num
  eps_small := by norm_num
  j n a := j (J (A T a) D (rad_pos (N+n))) e
  k n a := K (J (A T a) D (rad_pos (N+n))) e
  α n a := alpha (J (A T a) D (rad_pos (N+n))) e
  j_pos _ _ := zero_lt_one.trans_le (j_ge_one e (J_ge_one _ D _) he)
  k_nonneg _ _ _ := K_nonneg T D e he _ _ _
  j_step n a := J_step T D e E N he hs a (N+n) (Nat.le_add_right _ _)
  k_step n a u := K_step T D e E N he hs hK a (N+n) (Nat.le_add_right _ _) u
  form_step := by
    intro n a z u
    have he' (i : ℕ) := zero_lt_one.trans_le (j_ge_one e (J_ge_one (A T a) D (rad_pos i)) he)
    rw [complete_square _ (J_positive T D a _) (he' _),
      complete_square _ (J_positive T D a _) (he' _)]
    exact spectral T D a (N+n) _
  continuous_α n := (alpha_continuous T D e he (N+n)).comp continuous_subtypeVal
  C := (initial T D e E N he hE).choose
  C_nonneg := (initial T D e E N he hE).choose_spec.1
  initial := (initial T D e E N he hE).choose_spec.2

variable (he : ‖e‖ = 1) (hE : IsCompact E)
  (hs : Plane.Slow T (D e) E N (1/1000)) (hK : KComparison T D e E N)

local notation "d₀" => data T D e E N he hE hs hK

lemma at_zero (n : ℕ) (a : E) (x : F) :
    (d₀).J n a 0 x = j (J (A T a) D (rad_pos (N+n))) x := by
  have h₀ := J_positive T D a (N+n)
  have h₁ := zero_lt_one.trans_le (j_ge_one e (J_ge_one (A T a) D (rad_pos (N+n))) he)
  have h := complete_square e h₀ h₁ 0 x
  rw [zero_smul,zero_add] at h
  exact h

lemma defect_entry (n : ℕ) (a : ℂ) (x : F) :
    ⟪defectOp (point T a) D (rad_pos n) x,x⟫_ℝ =
      rad n ^ 2 * j (J (A T a) D (rad_pos n)) x := by
  rw [Oscillation.point_eq_A,defect_is_scaled_J,real_inner_smul_left,j_real]

include he hE hs hK in
theorem comparison : Comparison T (D e) D E N := by
  intro i hi m hm a ha x
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_trans hi hm)
  have hc := (d₀).compare_scaled (Nat.le_of_add_le_add_left hm) ⟨a,ha⟩ 0 x
    (rad (N+m)) (rad (N+i)) (rad_pos _)
  rw [at_zero,at_zero] at hc
  rw [defect_entry,defect_entry,scalar_weight T D e he,scalar_weight T D e he]
  exact hc

lemma normalized (a : E) : ⟪e,(d₀).alphaLim a⟫_ℂ = 1 := by
  have ht : Tendsto (fun n => ⟪e,(d₀).α n a⟫_ℂ) atTop (𝓝 ⟪e,(d₀).alphaLim a⟫_ℂ) :=
    tendsto_const_nhds.inner ((d₀).tendsto_alpha a)
  have hh (n : ℕ) : ⟪e,(d₀).α n a⟫_ℂ = 1 :=
    alpha_unit e (J_positive T D a (N+n)) ((d₀).j_pos n a)
  simp_rw [hh] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma dual_form (a : E) (n : ℕ) (u : F) :
    ‖⟪(d₀).alphaLim a,u⟫_ℂ‖ ^ 2 ≤ 10 / j (J (A T a) D (rad_pos (N+n))) e *
      j (J (A T a) D (rad_pos (N+n))) u := by
  have h := (d₀).dual_form n a 0 u
  rw [at_zero] at h
  simpa only [Schur.Data.pairing,Schur.Data.h,mul_zero,zero_add] using! h

lemma solve_dual (L G : Op) (hLG : L * G = 1) (hp : L.IsPositive) (he' : 0 < j L e)
    (v : F) (hv : ∀ u : F, ‖⟪v,u⟫_ℂ‖^2 ≤ 10 / j L e * j L u) :
    ⟪G v,v⟫_ℝ ≤ 32 / ⟪L e,e⟫_ℝ := by
  have h := hv (G v)
  have h₀ : L (G v) = v := by rw [←mul_apply_eq_comp,hLG,one_apply_eq_self]
  have hh : j L (G v) = ⟪G v,v⟫_ℝ := by rw [j_real,h₀,real_inner_comm]
  have hpos : 0 ≤ j L (G v) := hp.re_inner_nonneg_right _
  have heq : ‖⟪v,G v⟫_ℂ‖ = j L (G v) := by
    have hz : ⟪G v,v⟫_ℂ = (j L (G v) : ℂ) := by
      have hd := diagonal hp (G v)
      rwa [h₀] at hd
    rw [norm_inner_symm,hz,Complex.norm_real,Real.norm_of_nonneg hpos]
  rw [heq, sq] at h
  rw [← hh, ← j_real]
  refine le_trans ?_ (div_le_div_of_nonneg_right (by norm_num : (10:ℝ) ≤ 32) he'.le)
  rcases hpos.eq_or_lt with hz|hpos'
  · rw [← hz]
    exact div_nonneg (by norm_num) he'.le
  exact le_of_mul_le_mul_right h hpos'

lemma dual_bound (hc : commutator T = D.comp (D†)) (a : E) (i : ℕ) (hi : N ≤ i) :
    ⟪invJ (point T a) D (rad_pos i) ((d₀).alphaLim a),(d₀).alphaLim a⟫_ℝ ≤
      32 / ⟪J (point T a) D (rad_pos i) e,e⟫_ℝ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Oscillation.point_eq_A]
  exact solve_dual e _ _ (ContinuousLinearMap.ext
    (J_invJ (A T a) D (Rectangular.translated_defect T D a hc) (rad_pos (N+n))))
    (J_positive T D a (N+n)) ((d₀).j_pos n a) _ (dual_form T D e E N he hE hs hK a n)

include he hE hs hK in
theorem dual (hc : commutator T = D.comp (D†)) :
    Nonempty (LocalTree.Dual T D e E N) := by
  classical
  let g : ℂ → F := fun z => if hz : z ∈ E then (d₀).alphaLim ⟨z,hz⟩ else 0
  have hg (z : ℂ) (hz : z ∈ E) : g z = (d₀).alphaLim ⟨z,hz⟩ := dite_eq_left hz
  refine ⟨⟨g,continuousOn_iff_continuous_domRestrict.mpr ?_,?_,?_⟩⟩
  · have heq : E.domRestrict g = (d₀).alphaLim := funext fun z => hg z z.property
    rw [heq]
    exact (d₀).alpha_continuous
  · intro z hz
    rw [hg z hz]
    exact normalized T D e E N he hE hs hK ⟨z,hz⟩
  · intro z hz i hi
    rw [hg z hz]
    exact dual_bound T D e E N he hE hs hK hc ⟨z,hz⟩ i hi

/-- Both assertions of Proposition 6.1 on the original Hilbert space.
The dual field is continuous and thus bounded on the compact good set. -/
theorem proposition_6_1 (hc : commutator T = D.comp (D†))
    (he : ‖e‖ = 1) (hE : IsCompact E) (hs : Plane.Slow T (D e) E N (1/1000))
    (hK : KComparison T D e E N) :
    Comparison T (D e) D E N ∧ Nonempty (LocalTree.Dual T D e E N) :=
  ⟨comparison T D e E N he hE hs hK,dual T D e E N he hE hs hK hc⟩

end Hyponormal.SchurLink
