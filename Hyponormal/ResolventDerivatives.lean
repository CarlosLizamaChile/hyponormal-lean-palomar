module

public import Hyponormal.Correction
public import Hyponormal.Local
public import Hyponormal.Factor
public import Hyponormal.Determinant
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section


/-! # Real directional derivatives of the resolvent field in Section 4

The derivatives here use the operator norm. The ideal-norm differentiability
and Fredholm trace formula for the logarithmic determinant are separate issues.
-/
noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate InnerProduct
namespace Hyponormal.ResolventDerivatives
open Correction

section Calculus
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

lemma inverse_deriv {f : ℝ → R} {a : ℝ} {v : R}
    (h : HasDerivAt f v a) (hu : IsUnit (f a)) :
    HasDerivAt (fun t => Ring.inverse (f t))
      (-(Ring.inverse (f a) * v * Ring.inverse (f a))) a := by
  have hi : HasFDerivAt Ring.inverse
      (-mulLeftRight ℝ R (Ring.inverse (f a)) (Ring.inverse (f a))) (f a) := by
    obtain ⟨x,hx⟩ := hu
    rw [← hx, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse x
  exact hi.comp_hasDerivAt a h

def second (L V W : R) : R :=
  L * V * L * V * L + L * V * L * V * L - L * W * L

lemma inverse_second {f v : ℝ → R} {a : ℝ} {w : R}
    (h : ∀ t, HasDerivAt f (v t) t) (h' : HasDerivAt v w a)
    (hu : IsUnit (f a)) :
    HasDerivAt (deriv (fun t => Ring.inverse (f t)))
      (second (Ring.inverse (f a)) (v a) w) a := by
  have hd := inverse_deriv (h a) hu
  have e : deriv (fun t => Ring.inverse (f t)) =ᶠ[𝓝 a]
      fun t => -(Ring.inverse (f t) * v t * Ring.inverse (f t)) := by
    filter_upwards [(h a).continuousAt.eventually (Units.isOpen.eventually_mem hu)] with t ht
    exact (inverse_deriv (h t) ht).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  convert ((hd.mul h').mul hd).neg using 1
  simp only [second, Pi.mul_apply]
  noncomm_ring

omit [CompleteSpace R] in
lemma sandwich_deriv (P Q : R) {f : ℝ → R} {a : ℝ} {v : R}
    (h : HasDerivAt f v a) :
    HasDerivAt (fun t => 1 + P * f t * Q) (P * v * Q) a :=
  ((h.const_mul P).mul_const Q).const_add 1

lemma sandwich_second (P Q : R) {f v : ℝ → R} {a : ℝ} {w : R}
    (h : ∀ t, HasDerivAt f (v t) t) (h' : HasDerivAt v w a)
    (hu : IsUnit (f a)) :
    HasDerivAt (deriv (fun t => 1 + P * Ring.inverse (f t) * Q))
      (P * second (Ring.inverse (f a)) (v a) w * Q) a := by
  apply (((inverse_second h h' hu).const_mul P).mul_const Q).congr_of_eventuallyEq
  filter_upwards [(h a).continuousAt.eventually (Units.isOpen.eventually_mem hu)] with t ht
  have hd := inverse_deriv (h t) ht
  exact (sandwich_deriv P Q hd).deriv.trans
    (congrArg (fun y => P * y * Q) hd.deriv.symm)
end Calculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable (T D : H →L[ℂ] H) (a w h k : ℂ)

def Q (T : Op) (a w : ℂ) : Op :=
  A T a * ((A T a)†) + ‖w‖^2 • (1 : Op)

def V (T : Op) (a w h k : ℂ) : Op :=
  h • ((A T a)†) + (conj h) • (A T a) + (2 * (w * conj k).re) • (1 : Op)

def W (h k : ℂ) : Op :=
  (2 * (‖h‖^2 + ‖k‖^2)) • (1 : Op)

def R (T : Op) (a w : ℂ) : Op := Ring.inverse (Q T a w)
def field (T D : Op) (a w : ℂ) : Op := 1 + D† * R T a w * D

lemma Q_eq : Q T a w = normalOp ((A T a)†) ‖w‖ := by
  unfold Q normalOp
  rw [adjoint_adjoint]
  rfl

lemma unit (hw : w ≠ 0) : IsUnit (Q T a w) := by
  rw [Q_eq]
  exact (normalUnit ((A T a)†) (norm_pos_iff.mpr hw)).isUnit

lemma R_eq (hw : w ≠ 0) :
    R T a w = Correction.resolvent ((A T a)†) (norm_pos_iff.mpr hw) := by
  rw [R, Q_eq]
  exact Ring.inverse_unit (normalUnit ((A T a)†) (norm_pos_iff.mpr hw))

lemma field_eq (hw : w ≠ 0) :
    field T D a w = J (A T a) D (norm_pos_iff.mpr hw) := by
  rw [field, R_eq T a w hw, mul_assoc]
  rfl

omit [CompleteSpace H] in
lemma A_line (t : ℝ) : A T (a + t • h) = A T a + t • (h • (1 : Op)) := by
  unfold A
  rw [map_add, Algebra.algebraMap_eq_smul_one (t • h), smul_assoc]
  abel

lemma adj_line (t : ℝ) :
    (A T (a + t • h))† = (A T a)† + t • (conj h • (1 : Op)) := by
  rw [A_line, map_add, ← smul_assoc, map_smulₛₗ,
    show adjoint (1 : Op) = 1 from adjoint_id]
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_smul, Complex.coe_smul]

lemma norm_line (t : ℝ) :
    ‖w + t • k‖^2 = ‖w‖^2 + t * (2 * (w * conj k).re) + t^2 * ‖k‖^2 := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Complex.real_smul, map_mul, Complex.conj_ofReal,
    show w * ((t : ℂ) * conj k) = (t : ℂ) * (w * conj k) by ring,
    Complex.re_ofReal_mul]
  ring

lemma Q_line (t : ℝ) :
    Q T (a + t • h) (w + t • k) =
      Q T a w + t • V T a w h k + t^2 • ((‖h‖^2 + ‖k‖^2) • (1 : Op)) := by
  rw [Q, adj_line, A_line, norm_line, Q, V]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
    add_smul, smul_add]
  have m : h • (conj h • (1 : Op)) = ‖h‖^2 • (1 : Op) := by
    rw [smul_smul, Complex.mul_conj, Complex.coe_smul, Complex.normSq_eq_norm_sq]
  rw [smul_comm (conj h) t, smul_comm (conj h) h,m]
  simp only [← mul_smul, sq, mul_assoc]
  abel

lemma Q_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => Q T (a + x • h) (w + x • k))
      (V T a w h k + t • W (H := H) h k) t := by
  simp only [Q_line]
  have e := (((hasDerivAt_id t).smul_const (V T a w h k)).const_add (Q T a w)).add
    ((hasDerivAt_pow 2 t).smul_const ((‖h‖^2 + ‖k‖^2) • (1 : Op)))
  simpa only [id_eq, one_smul, Nat.cast_ofNat, Nat.reduceSub, pow_one, W,
    ← mul_smul, mul_assoc, mul_comm (2:ℝ) t] using! e

def line (T D : Op) (a w h k : ℂ) (t : ℝ) : Op :=
  field T D (a + t • h) (w + t • k)

theorem first_deriv (hw : w ≠ 0) :
    HasDerivAt (line T D a w h k)
      (D† * (-(R T a w * V T a w h k * R T a w)) * D) 0 := by
  have hu : IsUnit (Q T (a + (0 : ℝ) • h) (w + (0 : ℝ) • k)) := by simpa using unit T a w hw
  have e := sandwich_deriv (D†) D (inverse_deriv (Q_deriv T a w h k 0) hu)
  simpa only [line,field,R, zero_smul, add_zero] using! e

theorem second_deriv (hw : w ≠ 0) :
    HasDerivAt (deriv (line T D a w h k))
      (D† * second (R T a w) (V T a w h k) (W h k) * D) 0 := by
  have hu : IsUnit (Q T (a + (0 : ℝ) • h) (w + (0 : ℝ) • k)) := by simpa using unit T a w hw
  have h' : HasDerivAt (fun t : ℝ => V T a w h k + t • W (H := H) h k) (W h k) 0 := by
    simpa using! (((hasDerivAt_id (0:ℝ)).smul_const (W (H := H) h k)).const_add (V T a w h k))
  have e := sandwich_second (D†) D (Q_deriv T a w h k) h' hu
  simpa only [line,field,R, zero_smul, add_zero] using! e

section Curvature
open Determinant
variable {S : Type*} [Ring S] (p : Pair S)

def column (E H B D : S) : S := -(E * H * B * H * D)
def kernel (E H D : S) : S := -(E * H * H * D)

lemma middle :
    p.B * p.H * p.A + p.A * p.H * p.B + p.s * p.H + p.s * p.H - 2 =
    p.A * (p.H - p.G) * p.B + p.s * (p.H - p.G) := by
  have m : p.B * p.H * p.A + p.s * p.G = 1 := by
    rw [← p.intertwine, mul_assoc, p.central]
    exact (mul_add p.G (p.B * p.A) p.s).symm.trans p.G_left
  have n : p.A * p.G * p.B + p.s * p.H = 1 := by
    rw [← p.defect_AGA, add_sub_cancel]
  rw [mul_sub, sub_mul, mul_sub, eq_sub_of_add_eq m, eq_sub_of_add_eq n, show (2 : S) = 1 + 1 by norm_num]
  noncomm_ring

lemma curvature :
    p.E * p.H * (p.B * p.H * p.A + p.A * p.H * p.B + p.s * p.H + p.s * p.H - 2) * p.H * p.D =
    column p.E p.H p.A p.D * p.L * column p.E p.H p.B p.D +
      p.s * (kernel p.E p.H p.D * p.L * kernel p.E p.H p.D) := by
  have h : p.H * p.D * p.L * p.E * p.H = p.H - p.G := by
    rw [p.right_factor, p.resolvent_left]
  rw [middle, ← h, mul_add, ← mul_assoc (p.E * p.H) p.s, ← p.central]
  unfold column kernel
  noncomm_ring
end Curvature

open Determinant
def model (T D : Op) (a w : ℂ)
    (comm : (A T a)† * A T a = A T a * (A T a)† + D * D†) (hw : w ≠ 0) :
    Pair Op where
  A := A T a
  B := (A T a)†
  D := D
  E := D†
  s := ‖w‖^2 • (1 : Op)
  G := Correction.resolvent (A T a) (norm_pos_iff.mpr hw)
  H := R T a w
  central z := by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  defect := comm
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

section RingSum
variable {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [NormedAlgebra ℝ S]

omit [NormedAlgebra ℝ S] in
lemma second_xy (L B A : S) :
    second L (B+A) 2 + second L (Complex.I • (B-A)) 2 =
      (4 : ℕ) • (L * (B*L*A + A*L*B - 1) * L) := by
  unfold second
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul, show (2:S) = 1 + 1 by norm_num]
  noncomm_ring

omit [NormedAlgebra ℂ S] in
lemma second_uv (L : S) (u v : ℝ) :
    second L ((2*u) • (1:S)) 2 + second L ((2*v) • (1:S)) 2 =
      (4 : ℕ) • (L * (((u^2+v^2) • (1:S)) * L + ((u^2+v^2) • (1:S)) * L - 1) * L) := by
  have e (x : ℝ) : 2*x*(2*x) = x^2 + x^2 + x^2 + x^2 := by ring
  unfold second
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, e, add_smul,
    mul_one, one_mul, mul_sub, sub_mul, mul_add, add_mul, show (2:S) = 1 + 1 by norm_num]
  rw [show (4 : ℕ) = 1+1+1+1 by decide, add_smul, add_smul, add_smul, one_smul]
  abel
end RingSum

lemma coord_values :
    V T a w 1 0 = (A T a)† + A T a ∧
    V T a w Complex.I 0 = Complex.I • ((A T a)† - A T a) ∧
    V T a w 0 1 = (2*w.re) • (1:Op) ∧
    V T a w 0 Complex.I = (2*w.im) • (1:Op) := by
  simp [V, sub_eq_add_neg]

omit [CompleteSpace H] in
lemma W_values :
    W 1 0 = (2 : Op) ∧ W Complex.I 0 = (2 : Op) ∧
    W 0 1 = (2 : Op) ∧ W 0 Complex.I = (2 : Op) := by
  norm_num [W, two_smul]

/-- Laplacian on the four real coordinate lines. -/
def laplace (T D : Op) (a w : ℂ) : Op :=
  deriv (deriv (line T D a w 1 0)) 0 +
  deriv (deriv (line T D a w Complex.I 0)) 0 +
  (deriv (deriv (line T D a w 0 1)) 0 +
   deriv (deriv (line T D a w 0 Complex.I)) 0)

lemma real_laplacian (hw : w ≠ 0) :
    laplace T D a w =
    (4:ℕ) • (D† * R T a w *
      ((A T a)† * R T a w * A T a + A T a * R T a w * (A T a)† +
      (‖w‖^2 • (1:Op)) * R T a w + (‖w‖^2 • (1:Op)) * R T a w - 2) * R T a w * D) := by
  obtain ⟨x,y,u,v⟩ := coord_values T a w
  obtain ⟨sx,sy,su,sv⟩ := W_values (H := H)
  rw [laplace, (second_deriv T D a w 1 0 hw).deriv,
    (second_deriv T D a w Complex.I 0 hw).deriv,
    (second_deriv T D a w 0 1 hw).deriv, (second_deriv T D a w 0 Complex.I hw).deriv,
    x,y,u,v,sx,sy,su,sv]
  have e : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  simp only [← add_mul, ← mul_add]
  rw [second_xy, second_uv, e, ← smul_add, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [show (2:Op) = 1+1 by norm_num]
  noncomm_ring

lemma selfadj (hw : w ≠ 0) : (R T a w)† = R T a w := by
  have hn : (Q T a w)† = Q T a w := by
    rw [Q, ← star_eq_adjoint, star_add, star_mul, star_smul, star_trivial (‖w‖^2),
      star_one, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint]
  have he : R T a w * Q T a w = 1 := by
    rw [R_eq T a w hw, Q_eq]
    exact (normalUnit ((A T a)†) (norm_pos_iff.mpr hw)).inv_val
  have hh := congrArg star he
  rw [star_mul, star_eq_adjoint, hn, star_eq_adjoint, star_one] at hh
  calc
    _ = (R T a w * Q T a w) * (R T a w)† := by rw [he, one_mul]
    _ = _ := by rw [mul_assoc,hh,mul_one]

def da (T D : Op) (a w : ℂ) : Op := column (D†) (R T a w) ((A T a)†) D
def ds (T D : Op) (a w : ℂ) : Op := kernel (D†) (R T a w) D
def dw (T D : Op) (a w : ℂ) : Op := conj w • ds T D a w

lemma da_star (hw : w ≠ 0) :
    (da T D a w)† = column (D†) (R T a w) (A T a) D := by
  unfold da column
  rw [← star_eq_adjoint]
  simp only [star_neg, star_mul, star_eq_adjoint, adjoint_adjoint, selfadj T a w hw, mul_assoc]

lemma ds_star (hw : w ≠ 0) :
    (ds T D a w)† = ds T D a w := by
  unfold ds kernel
  rw [← star_eq_adjoint]
  simp only [star_neg, star_mul, star_eq_adjoint, adjoint_adjoint, selfadj T a w hw, mul_assoc]

lemma xy_derivatives (hw : w ≠ 0) :
    deriv (line T D a w 1 0) 0 = da T D a w + (da T D a w)† ∧
    deriv (line T D a w Complex.I 0) 0 = Complex.I • (da T D a w - (da T D a w)†) := by
  obtain ⟨x,y,-⟩ := coord_values T a w
  rw [(first_deriv T D a w 1 0 hw).deriv, (first_deriv T D a w Complex.I 0 hw).deriv,
    x,y,da_star T D a w hw]
  unfold da column
  constructor <;> simp only [sub_eq_add_neg, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_neg, mul_neg, neg_mul, mul_assoc, neg_add, neg_neg]

lemma uv_derivatives (hw : w ≠ 0) :
    deriv (line T D a w 0 1) 0 = (2 * w.re) • ds T D a w ∧
    deriv (line T D a w 0 Complex.I) 0 = (2 * w.im) • ds T D a w := by
  obtain ⟨-, -,u,v⟩ := coord_values T a w
  rw [(first_deriv T D a w 0 1 hw).deriv, (first_deriv T D a w 0 Complex.I hw).deriv,u,v]
  simp only [ds,kernel,mul_smul_comm,smul_mul_assoc,mul_one,mul_neg,neg_mul,mul_assoc,smul_neg,
    and_self]

theorem laplacian_formula
    (comm : (A T a)† * A T a = A T a * (A T a)† + D * D†) (hw : w ≠ 0) :
    laplace T D a w = (4:ℕ) •
      ((da T D a w)† * invJ (A T a) D (norm_pos_iff.mpr hw) * da T D a w +
       (dw T D a w)† * invJ (A T a) D (norm_pos_iff.mpr hw) * dw T D a w) := by
  rw [real_laplacian T D a w hw, da_star T D a w hw, dw, map_smulₛₗ, ds_star T D a w hw]
  conv_rhs =>
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, starRingEnd_self_apply,
      Complex.mul_conj, Complex.coe_smul, Complex.normSq_eq_norm_sq]
  have e := curvature (model T D a w comm hw)
  dsimp only [model] at e
  conv_rhs at e => rw [smul_mul_assoc, one_mul]
  rw [e]
  rfl

lemma translated_defect (hc : commutator T = D * D†) :
    (A T a)† * A T a = A T a * (A T a)† + D * D† := by
  have e : T† * T = T * T† + D * D† := by
    rw [commutator, sub_eq_iff_eq_add] at hc
    exact hc.trans (add_comm _ _)
  unfold A
  rw [Algebra.algebraMap_eq_smul_one, map_sub, map_smulₛₗ,
    show adjoint (1:Op) = 1 from adjoint_id]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, e, smul_sub]
  rw [smul_comm (conj a) a]
  abel

/-- The operator identity for the four ordinary real second derivatives
of J on the punctured domain. The transformation from the original
self-commutator to the translated operator is performed inside the proof. -/
theorem laplacian_of_commutator (hc : commutator T = D * D†) (hw : w ≠ 0) :
    laplace T D a w = (4:ℕ) •
      ((da T D a w)† * invJ (A T a) D (norm_pos_iff.mpr hw) * da T D a w +
       (dw T D a w)† * invJ (A T a) D (norm_pos_iff.mpr hw) * dw T D a w) :=
  laplacian_formula T D a w (translated_defect T D a hc) hw
end Hyponormal.ResolventDerivatives
