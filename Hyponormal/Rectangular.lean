module

public import Hyponormal.ResolventDerivatives

@[expose] public section


/-! Section 4 for arbitrary Hilbert-space domain K of the factor D.
The proof first differentiates on H and then transfers the derivatives
through the bounded linear map B ↦ D† B D. -/
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate InnerProduct
namespace Hyponormal.Rectangular
open Correction ResolventDerivatives
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
local notation "Op" => (H →L[ℂ] H)
local notation "Out" => (K →L[ℂ] K)
variable (T : H →L[ℂ] H) (D : K →L[ℂ] H) (a w h k : ℂ)

def pack (D : K →L[ℂ] H) : Op →L[ℂ] Out :=
  (compL ℂ K H K (D†)).comp (precomp H D)

lemma pack_apply (B : Op) : pack D B = (D†).comp (B.comp D) := rfl

def family (T : Op) (D : K →L[ℂ] H) (a w : ℂ) : Out := 1 + pack D (R T a w)

lemma family_eq (hw : w ≠ 0) :
    family T D a w = J (A T a) D (norm_pos_iff.mpr hw) := by
  rw [family,R_eq T a w hw]
  rfl

def path (T : Op) (D : K →L[ℂ] H) (a w h k : ℂ) (t : ℝ) : Out :=
  family T D (a + t • h) (w + t • k)

theorem first (hw : w ≠ 0) :
    HasDerivAt (path T D a w h k)
      (pack D (-(R T a w * V T a w h k * R T a w))) 0 := by
  have hu : IsUnit (Q T (a + (0 : ℝ) • h) (w + (0 : ℝ) • k)) := by simpa using unit T a w hw
  have e := inverse_deriv (Q_deriv T a w h k 0) hu
  have hd := ((pack D).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 e
  simpa only [path,family,R,zero_smul,add_zero,coe_restrictScalars',Function.comp_def] using!
    hd.const_add 1

theorem second_path (hw : w ≠ 0) :
    HasDerivAt (deriv (path T D a w h k))
      (pack D (second (R T a w) (V T a w h k) (W h k))) 0 := by
  have hu : IsUnit (Q T (a + (0 : ℝ) • h) (w + (0 : ℝ) • k)) := by simpa using unit T a w hw
  have h' : HasDerivAt (fun t : ℝ => V T a w h k + t • W (H := H) h k) (W h k) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (W (H := H) h k)).const_add (V T a w h k))
  have h₂ := inverse_second (Q_deriv T a w h k) h' hu
  simp only [zero_smul,add_zero] at h₂
  apply (((pack D).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h₂).congr_of_eventuallyEq
  filter_upwards [(Q_deriv T a w h k 0).continuousAt.eventually
    (Units.isOpen.eventually_mem hu)] with t ht
  have h₁ := inverse_deriv (Q_deriv T a w h k t) ht
  exact (((((pack D).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h₁).const_add 1).deriv).trans
    (congrArg (fun X => pack D X) h₁.deriv.symm)

def lap (T : Op) (D : K →L[ℂ] H) (a w : ℂ) : Out :=
  deriv (deriv (path T D a w 1 0)) 0 +
  deriv (deriv (path T D a w Complex.I 0)) 0 +
  (deriv (deriv (path T D a w 0 1)) 0 +
   deriv (deriv (path T D a w 0 Complex.I)) 0)

lemma transfer (hw : w ≠ 0) :
    deriv (path T D a w h k) 0 = pack D (deriv (line T 1 a w h k) 0) ∧
    deriv (deriv (path T D a w h k)) 0 = pack D (deriv (deriv (line T 1 a w h k)) 0) := by
  rw [(first T D a w h k hw).deriv,(first_deriv T 1 a w h k hw).deriv,
    (second_path T D a w h k hw).deriv,(second_deriv T 1 a w h k hw).deriv,
    show (1:Op)† = 1 from adjoint_id, one_mul, one_mul, mul_one, mul_one]
  exact ⟨rfl,rfl⟩

lemma transfer_lap (hw : w ≠ 0) :
    lap T D a w = pack D (laplace T 1 a w) := by
  rw [lap,(transfer T D a w 1 0 hw).2,(transfer T D a w Complex.I 0 hw).2,
    (transfer T D a w 0 1 hw).2,(transfer T D a w 0 Complex.I hw).2,
    laplace, map_add,map_add,map_add]

lemma pack_adjoint (B : Op) : (pack D B)† = pack D (B†) := by
  rw [pack_apply, adjoint_comp, adjoint_comp, adjoint_adjoint, pack_apply, comp_assoc]

lemma derivatives (hw : w ≠ 0) :
    let Z := pack D (da T 1 a w)
    let B := pack D (ds T 1 a w)
    deriv (path T D a w 1 0) 0 = Z + Z† ∧
    deriv (path T D a w Complex.I 0) 0 = Complex.I • (Z - Z†) ∧
    deriv (path T D a w 0 1) 0 = (2 * w.re) • B ∧
    deriv (path T D a w 0 Complex.I) 0 = (2 * w.im) • B := by
  dsimp only
  obtain ⟨x,y⟩ := xy_derivatives T 1 a w hw
  obtain ⟨u,v⟩ := uv_derivatives T 1 a w hw
  rw [(transfer T D a w 1 0 hw).1,(transfer T D a w Complex.I 0 hw).1,
    (transfer T D a w 0 1 hw).1,(transfer T D a w 0 Complex.I hw).1,x,y,u,v,
    map_add,map_smul,map_sub,map_smul_of_tower,map_smul_of_tower,pack_adjoint]
  exact ⟨rfl,rfl,rfl,rfl⟩

open Determinant
/-- Package only the two resolvents and the difference of their inverses.
The product DD† is an endomorphism even for a rectangular factor. -/
def relation (T : Op) (D : K →L[ℂ] H) (a w : ℂ)
    (comm : (A T a)† * A T a = A T a * (A T a)† + D.comp (D†)) (hw : w ≠ 0) :
    Pair Op where
  A := A T a
  B := (A T a)†
  D := D.comp (D†)
  E := 1
  s := ‖w‖^2 • (1 : Op)
  G := Correction.resolvent (A T a) (norm_pos_iff.mpr hw)
  H := R T a w
  central z := by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  defect := by rw [mul_one]; exact comm
  G_left := (normalUnit (A T a) (norm_pos_iff.mpr hw)).inv_val
  G_right := (normalUnit (A T a) (norm_pos_iff.mpr hw)).val_inv
  H_left := by
    change R T a w * Q T a w = 1
    rw [R_eq T a w hw, Q_eq]
    exact (normalUnit ((A T a)†) (norm_pos_iff.mpr hw)).inv_val
  H_right := by
    change Q T a w * R T a w = 1
    rw [R_eq T a w hw, Q_eq]
    exact (normalUnit ((A T a)†) (norm_pos_iff.mpr hw)).val_inv


variable (comm : (A T a)† * A T a = A T a * (A T a)† + D.comp (D†))
include comm

lemma difference (hw : w ≠ 0) (x : H) :
    (R T a w - Correction.resolvent (A T a) (norm_pos_iff.mpr hw)) x =
    R T a w (D (invJ (A T a) D (norm_pos_iff.mpr hw) ((D†) (R T a w x)))) := by
  have e := (relation T D a w comm hw).resolvent_left
  dsimp only [relation] at e
  rw [mul_one] at e
  rw [← e,mul_apply_eq_comp,mul_apply_eq_comp,comp_apply]
  have h := Y_alt (A T a) D comm (norm_pos_iff.mpr hw) ((D†) (R T a w x))
  rw [← R_eq T a w hw] at h
  exact h

lemma packed_product (hw : w ≠ 0) (M N : Op) :
    pack D (M * (R T a w - Correction.resolvent (A T a) (norm_pos_iff.mpr hw)) * N) =
    pack D (M * R T a w) * invJ (A T a) D (norm_pos_iff.mpr hw) * pack D (R T a w * N) := by
  ext x
  simp only [pack_apply,comp_apply,mul_apply_eq_comp,difference T D a w comm hw]

lemma unpacked (hw : w ≠ 0) :
    let Z := R T a w - Correction.resolvent (A T a) (norm_pos_iff.mpr hw)
    laplace T 1 a w = (4:ℕ) •
      ((R T a w * A T a) * Z * ((A T a)† * R T a w) +
        ‖w‖^2 • (R T a w * Z * R T a w)) := by
  dsimp only
  have e := middle (relation T D a w comm hw)
  dsimp only [relation] at e
  rw [real_laplacian T 1 a w hw,show (1:Op)† = 1 from adjoint_id,one_mul,mul_one,e,
    mul_add,add_mul,smul_mul_assoc,one_mul,mul_smul_comm,smul_mul_assoc]
  simp only [mul_assoc]

theorem laplacian_formula (hw : w ≠ 0) :
    let Z := pack D (da T 1 a w)
    let U := pack D (dw T 1 a w)
    let L := invJ (A T a) D (norm_pos_iff.mpr hw)
    lap T D a w = (4:ℕ) • (Z† * L * Z + U† * L * U) := by
  dsimp only
  rw [transfer_lap T D a w hw,unpacked T D a w comm hw,map_nsmul,map_add,map_smul_of_tower,
    packed_product T D a w comm hw,packed_product T D a w comm hw,
    pack_adjoint,da_star T 1 a w hw,pack_adjoint,dw,map_smulₛₗ,ds_star T 1 a w hw,
    map_smul,map_smul,starRingEnd_self_apply]
  conv_rhs =>
    rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.mul_conj,
      Complex.coe_smul,Complex.normSq_eq_norm_sq]
  simp only [da,column,ds,kernel,show (1:Op)† = 1 from adjoint_id,one_mul,mul_one,
    map_neg,neg_mul,mul_neg,neg_neg,mul_assoc]

omit comm

lemma translated_defect (hc : commutator T = D.comp (D†)) :
    (A T a)† * A T a = A T a * (A T a)† + D.comp (D†) := by
  have e : T† * T = T * T† + D.comp (D†) := by
    rw [commutator, sub_eq_iff_eq_add] at hc
    exact hc.trans (add_comm _ _)
  unfold A
  rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smulₛₗ,
    show adjoint (1:Op) = 1 from adjoint_id]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, e, smul_sub]
  rw [smul_comm (conj a) a]
  abel


theorem laplacian_of_commutator (hc : commutator T = D.comp (D†)) (hw : w ≠ 0) :
    let Z := pack D (da T 1 a w)
    let U := pack D (dw T 1 a w)
    let L := invJ (A T a) D (norm_pos_iff.mpr hw)
    lap T D a w = (4:ℕ) • (Z† * L * Z + U† * L * U) :=
  laplacian_formula T D a w (translated_defect T D a hc) hw

end Hyponormal.Rectangular
