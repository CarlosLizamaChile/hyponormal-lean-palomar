module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Section 6. Schur comparison on a dyadic tail

The index n denotes the radius r₀ / 2^n. The input is a family of Schur
forms on ℂ × H. We use Mathlib's convention for the inner product, so
`inner ℂ α u` is the linear functional α* acting on u. The hypotheses are
pointwise order inequalities for the forms, *before* telescoping. There is
no dimension or finite rank assumption. The inverse estimate is proved
by testing the dual functional, without constructing a square root of K.
-/

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Hyponormal.Schur

variable {E H : Type*} [TopologicalSpace E] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- Quadratic form of a Schur block, with k = ⟨K u, u⟩. -/
def form (j k : ℝ) (α : H) (z : ℂ) (u : H) : ℝ :=
  j * ‖z + ⟪α, u⟫_ℂ‖ ^ 2 + k

/-- The data at the start of §6. C bounds the square root of the
normalized initial Schur form on the unit ball. -/
structure Data (E H : Type*) [TopologicalSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  ε : ℝ
  eps_nonneg : 0 ≤ ε
  eps_small : ε ≤ 1 / 10
  j : ℕ → E → ℝ
  k : ℕ → E → H → ℝ
  α : ℕ → E → H
  j_pos : ∀ n a, 0 < j n a
  k_nonneg : ∀ n a u, 0 ≤ k n a u
  j_step : ∀ n a, 4 * Real.exp (-ε) * j n a ≤ j (n + 1) a
  k_step : ∀ n a u, k (n + 1) a u ≤ Real.exp ε * k n a u
  form_step : ∀ n a z u,
    form (j (n + 1) a) (k (n + 1) a u) (α (n + 1) a) z u ≤
      4 * form (j n a) (k n a u) (α n a) z u
  continuous_α : ∀ n, Continuous (α n)
  C : ℝ
  C_nonneg : 0 ≤ C
  initial : ∀ a u, k 0 a u ≤ j 0 a * (C * ‖u‖) ^ 2

namespace Data

variable (D : Data E H)

def J (n : ℕ) (a : E) (z : ℂ) (u : H) : ℝ :=
  form (D.j n a) (D.k n a u) (D.α n a) z u

def rad (n : ℕ) (a : E) (u : H) := Real.sqrt (D.k n a u / D.j n a)

lemma rad_nonneg (n : ℕ) (a : E) (u : H) : 0 ≤ D.rad n a u :=
  Real.sqrt_nonneg _

lemma rad_sq (n : ℕ) (a : E) (u : H) :
    D.j n a * D.rad n a u ^ 2 = D.k n a u := by
  unfold rad
  rw [Real.sq_sqrt (div_nonneg (D.k_nonneg n a u) (D.j_pos n a).le),
    mul_div_cancel₀ _ (D.j_pos n a).ne']

lemma J_eq (n : ℕ) (a : E) (z : ℂ) (u : H) :
    D.J n a z u = D.j n a * (‖z + ⟪D.α n a, u⟫_ℂ‖ ^ 2 + D.rad n a u ^ 2) := by
  rw [mul_add, D.rad_sq]
  rfl

lemma j_grows (n : ℕ) (a : E) : (10 / 3 : ℝ) * D.j n a ≤ D.j (n+1) a := by
  apply le_trans _ (D.j_step n a)
  apply mul_le_mul_of_nonneg_right _ (D.j_pos n a).le
  linarith [Real.add_one_le_exp (-D.ε), D.eps_small]

lemma k_grows (n : ℕ) (a : E) (u : H) :
    D.k (n+1) a u ≤ (6 / 5 : ℝ) * D.k n a u := by
  apply le_trans (D.k_step n a u)
  apply mul_le_mul_of_nonneg_right _ (D.k_nonneg n a u)
  apply le_trans (Real.exp_bound_div_one_sub_of_interval D.eps_nonneg
    (by linarith [D.eps_small]))
  rw [div_le_iff₀ (by linarith [D.eps_small] : 0 < 1 - D.ε)]
  linarith [D.eps_small]

/-- The normalized radii contract geometrically. -/
lemma rad_step (n : ℕ) (a : E) (u : H) :
    D.rad (n+1) a u ≤ 3 / 5 * D.rad n a u := by
  have hr := D.rad_nonneg n a u
  refine le_of_sq_le_sq ?_ (by positivity)
  apply le_of_mul_le_mul_left _ (D.j_pos (n+1) a)
  rw [D.rad_sq]
  calc
    D.k (n+1) a u ≤ (6 / 5 : ℝ) * D.k n a u := D.k_grows n a u
    _ = (10 / 3 * D.j n a) * (3 / 5 * D.rad n a u) ^ 2 := by
      rw [← D.rad_sq n a u]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (D.j_grows n a) (sq_nonneg _)

/-- Insert the scalar cancelling the large square at the coarser radius. -/
lemma cancel_step (n : ℕ) (a : E) (u : H) :
    D.j (n+1) a * ‖⟪D.α (n+1) a - D.α n a, u⟫_ℂ‖ ^ 2 ≤ 4 * D.k n a u := by
  have h := D.form_step n a (-⟪D.α n a, u⟫_ℂ) u
  simp only [form, neg_add_cancel, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add] at h
  rw [inner_sub_left, sub_eq_neg_add]
  exact (le_add_of_nonneg_right (D.k_nonneg (n+1) a u)).trans h

lemma alpha_step (n : ℕ) (a : E) (u : H) :
    ‖⟪D.α (n+1) a - D.α n a, u⟫_ℂ‖ ≤ 6 / 5 * D.rad n a u := by
  have hr := D.rad_nonneg n a u
  refine le_of_sq_le_sq ?_ (by positivity)
  apply le_of_mul_le_mul_left _ (D.j_pos (n+1) a)
  apply le_trans (D.cancel_step n a u)
  calc
    4 * D.k n a u ≤ 24 / 5 * D.k n a u := by linarith [D.k_nonneg n a u]
    _ = (10 / 3 * D.j n a) * (6 / 5 * D.rad n a u) ^ 2 := by
      rw [← D.rad_sq n a u]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (D.j_grows n a) (sq_nonneg _)

/-- Finite form of (6.4). Induct on the number of steps, adding the
first step to a tail whose normalized radius is at most three fifths. -/
theorem telescope {n m : ℕ} (hnm : n ≤ m) (a : E) (u : H) :
    ‖⟪D.α m a - D.α n a, u⟫_ℂ‖ ≤ 3 * D.rad n a u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d generalizing n with
  | zero =>
    simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (D.rad_nonneg n a u))
  | succ d ih =>
    rw [show n + (d+1) = n+1+d by omega,
      ← sub_add_sub_cancel (D.α (n+1+d) a) (D.α (n+1) a) (D.α n a),
      inner_add_left]
    apply le_trans (norm_add_le _ _)
    linarith only [ih (n := n + 1) (by omega), D.alpha_step n a u, D.rad_step n a u]

lemma rad_antitone (a : E) (u : H) : Antitone fun n => D.rad n a u := by
  apply antitone_nat_of_succ_le
  intro n
  exact (D.rad_step n a u).trans (by linarith [D.rad_nonneg n a u])

/-- Comparison with the sharper constant 19, valid on all vectors,
including those making the coarser square vanish. -/
theorem compare {n m : ℕ} (hnm : n ≤ m) (a : E) (z : ℂ) (u : H) :
    D.J m a z u ≤ 19 * (D.j m a / D.j n a) * D.J n a z u := by
  have ht := D.telescope hnm a u
  have hnorm : ‖z + ⟪D.α m a, u⟫_ℂ‖ ≤
      ‖z + ⟪D.α n a, u⟫_ℂ‖ + 3 * D.rad n a u := by
    have hh := (norm_add_le (z + ⟪D.α n a, u⟫_ℂ) ⟪D.α m a - D.α n a, u⟫_ℂ).trans
      (add_le_add (le_refl _) ht)
    rw [inner_sub_left, add_assoc, add_sub_cancel] at hh
    exact hh
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hk := pow_le_pow_left₀ (D.rad_nonneg m a u) (D.rad_antitone a u hnm) 2
  rw [D.J_eq m, D.J_eq n]
  calc
    _ ≤ D.j m a * (19 * (‖z + ⟪D.α n a, u⟫_ℂ‖ ^ 2 + D.rad n a u ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (D.j_pos m a).le
      linarith only [hs, hk, sq_nonneg (‖z + ⟪D.α n a, u⟫_ℂ‖ - 3 * D.rad n a u),
        sq_nonneg ‖z + ⟪D.α n a, u⟫_ℂ‖]
    _ = _ := by field_simp [(D.j_pos n a).ne']

/-- Equation (6.2). r and R can be arbitrary positive scaling factors. -/
theorem compare_scaled {n m : ℕ} (hnm : n ≤ m) (a : E) (z : ℂ) (u : H)
    (r R : ℝ) (hR : 0 < R) :
    r ^ 2 * D.J m a z u ≤ 32 * ((r ^ 2 * D.j m a) / (R ^ 2 * D.j n a)) *
      (R ^ 2 * D.J n a z u) := by
  have hj := D.j_pos n a
  have hm := D.j_pos m a
  have hJ : 0 ≤ D.J n a z u := by rw [D.J_eq]; positivity
  apply le_trans (mul_le_mul_of_nonneg_left (D.compare hnm a z u) (sq_nonneg r))
  calc
    _ ≤ r ^ 2 * (32 * (D.j m a / D.j n a) * D.J n a z u) := by
      gcongr
      norm_num
    _ = _ := by field_simp

lemma rad_decay (n : ℕ) (a : E) (u : H) :
    D.rad n a u ≤ (3 / 5 : ℝ) ^ n * (D.C * ‖u‖) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    refine le_of_sq_le_sq ?_ (mul_nonneg D.C_nonneg (norm_nonneg u))
    apply le_of_mul_le_mul_left _ (D.j_pos 0 a)
    rw [D.rad_sq]
    exact D.initial a u
  | succ n ih =>
    apply le_trans (D.rad_step n a u)
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

def err (n : ℕ) : ℝ := 3 * (3 / 5 : ℝ) ^ n * D.C

lemma err_tendsto : Tendsto D.err atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (3 / 5 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [mul_zero,zero_mul] using! (hp.const_mul 3).mul_const D.C

/-- Testing (6.4) on the difference vector itself gives a norm estimate
with the same constants at every centre. -/
theorem dist_le {n m : ℕ} (hnm : n ≤ m) (a : E) :
    dist (D.α m a) (D.α n a) ≤ D.err n := by
  let x := D.α m a - D.α n a
  have hx : ‖⟪x, x⟫_ℂ‖ ≤ 3 * ((3 / 5 : ℝ)^n * (D.C * ‖x‖)) :=
    (D.telescope hnm a x).trans (mul_le_mul_of_nonneg_left
      (D.rad_decay n a x) (by norm_num))
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at hx
  rw [dist_eq_norm_sub]
  change ‖x‖ ≤ D.err n
  by_cases hz : ‖x‖ = 0
  · rw [hz]
    unfold err
    have := D.C_nonneg
    positivity
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hz))
    unfold err
    linarith only [hx]

variable [CompleteSpace H]

lemma exists_limit (a : E) :
    ∃ v : H, Tendsto (fun n => D.α n a) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_le_tendsto_0' D.err ?_ D.err_tendsto
  intro n m hnm
  rw [dist_comm]
  exact D.dist_le hnm a

/-- The limiting lower component of the dual vector. -/
def alphaLim (a : E) : H := (D.exists_limit a).choose

lemma tendsto_alpha (a : E) : Tendsto (fun n => D.α n a) atTop (𝓝 (D.alphaLim a)) :=
  (D.exists_limit a).choose_spec

theorem tendsto_uniformly_alpha : TendstoUniformly D.α D.alphaLim atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro δ hδ
  filter_upwards [D.err_tendsto.eventually (gt_mem_nhds hδ)] with n hn
  intro a
  apply lt_of_le_of_lt _ hn
  exact le_of_tendsto ((D.tendsto_alpha a).dist tendsto_const_nhds)
    ((eventually_ge_atTop n).mono fun _ hm => D.dist_le hm a)

theorem alpha_continuous : Continuous D.alphaLim :=
  D.tendsto_uniformly_alpha.continuous (Frequently.of_forall D.continuous_α)

/-- Equation (6.4) at the limiting radius zero. -/
theorem telescope_limit (n : ℕ) (a : E) (u : H) :
    ‖⟪D.alphaLim a - D.α n a, u⟫_ℂ‖ ≤ 3 * D.rad n a u := by
  have hh : Tendsto (fun m => ‖⟪D.α m a - D.α n a, u⟫_ℂ‖) atTop
      (𝓝 ‖⟪D.alphaLim a - D.α n a, u⟫_ℂ‖) :=
    (((D.tendsto_alpha a).sub tendsto_const_nhds).inner
      (𝕜 := ℂ) tendsto_const_nhds).norm
  exact le_of_tendsto hh ((eventually_ge_atTop n).mono fun _ hm => D.telescope hm a u)

def h (a : E) : ℂ × H := (1, D.alphaLim a)

theorem continuous_h : Continuous D.h :=
  continuous_const.prodMk D.alpha_continuous

theorem bounded_h [CompactSpace E] : ∃ B : ℝ, ∀ a, ‖D.h a‖ ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn D.continuous_h.continuousOn
  exact ⟨B, fun a => hB a (Set.mem_univ a)⟩

/-- Inner product in the orthogonal direct-sum coordinates. The ambient
product type need not be given the Euclidean norm. -/
def pairing (x y : ℂ × H) : ℂ := star x.1 * y.1 + ⟪x.2, y.2⟫_ℂ

theorem h_normalized (a : E) : pairing (D.h a) (1, 0) = 1 := by
  simp [pairing, h]

/-- A dual bound that does not need any invertibility assumption on J.
The sharp constant for the two scalar terms is 1² + 3² = 10. -/
theorem dual_form (n : ℕ) (a : E) (z : ℂ) (u : H) :
    ‖pairing (D.h a) (z, u)‖ ^ 2 ≤ 10 / D.j n a * D.J n a z u := by
  have hnorm : ‖z + ⟪D.alphaLim a, u⟫_ℂ‖ ≤
      ‖z + ⟪D.α n a, u⟫_ℂ‖ + 3 * D.rad n a u := by
    have hh := (norm_add_le (z + ⟪D.α n a, u⟫_ℂ) ⟪D.alphaLim a - D.α n a, u⟫_ℂ).trans
      (add_le_add (le_refl _) (D.telescope_limit n a u))
    rw [inner_sub_left, add_assoc, add_sub_cancel] at hh
    exact hh
  simp only [pairing, h, star_one, one_mul]
  rw [D.J_eq, ← mul_assoc, div_mul_cancel₀ _ (D.j_pos n a).ne']
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
  linarith only [sq_nonneg (3 * ‖z + ⟪D.α n a, u⟫_ℂ‖ - D.rad n a u)]

/-- Inverse estimate (6.3), with 10 in place of 32. The map A represents
J in block coordinates and x is any solution of A x = h. In particular one
can take x = J⁻¹ h. No assumption on the inverse norm is used. -/
theorem dual_inverse (n : ℕ) (a : E) (A : ℂ × H → ℂ × H)
    (hA : ∀ p, pairing (A p) p = (D.J n a p.1 p.2 : ℂ))
    (x : ℂ × H) (hx : A x = D.h a) :
    ‖pairing (D.h a) x‖ ≤ 10 / D.j n a := by
  have hJ : 0 ≤ D.J n a x.1 x.2 := by
    rw [D.J_eq]
    exact mul_nonneg (D.j_pos n a).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have heq : ‖pairing (D.h a) x‖ = D.J n a x.1 x.2 := by
    rw [← hx, hA, Complex.norm_real, Real.norm_of_nonneg hJ]
  have ht : ‖pairing (D.h a) x‖ ^ 2 ≤ 10 / D.j n a * D.J n a x.1 x.2 :=
    D.dual_form n a x.1 x.2
  rw [heq, sq] at ht
  rw [heq]
  rcases hJ.eq_or_lt with hz | hp
  · rw [← hz]
    exact div_nonneg (by norm_num) (D.j_pos n a).le
  · exact le_of_mul_le_mul_right ht hp

end Data


/-! ## Interface with positive operators in orthogonal block coordinates

This part derives the input above from a symmetric operator family. We
retain as assumptions the order estimate of the preceding reflection
lemma, the slow variation of b, and the one-step spectral comparison.
The Schur decomposition itself is proved here.
-/

namespace Blocks

open Data
open scoped ComplexConjugate

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (ℂ × H) →L[ℂ] (ℂ × H)

def unitVec : ℂ × H := (1, 0)

def Q (A : Op H) (p : ℂ × H) : ℝ := (pairing (A p) p).re

def entry (A : Op H) : ℝ := Q A unitVec

def off (A : Op H) : H := (entry A : ℂ)⁻¹ • (A unitVec).2

def remForm (A : Op H) (u : H) : ℝ := Q A (-⟪off A, u⟫_ℂ, u)

def Symm (A : Op H) : Prop := ∀ p q, pairing (A p) q = pairing p (A q)

lemma pair_conj (x y : ℂ × H) : conj (pairing x y) = pairing y x := by
  simp only [pairing, ← starRingEnd_apply, map_add, map_mul, inner_conj_symm]
  simp [mul_comm]

lemma pair_lin (x y v : ℂ × H) (t : ℂ) :
    pairing x (y + t • v) = pairing x y + t * pairing x v := by
  simp only [pairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, inner_add_right, inner_smul_right]
  ring

lemma pair_antilinear (x y v : ℂ × H) (t : ℂ) :
    pairing (x + t • v) y = pairing x y + conj t * pairing v y := by
  rw [← pair_conj y, pair_lin, map_add, map_mul, pair_conj, pair_conj]

lemma real_Q {A : Op H} (hA : Symm A) (p : ℂ × H) :
    pairing (A p) p = (Q A p : ℂ) := by
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  rw [pair_conj, hA]

lemma entry_eq {A : Op H} (hA : Symm A) : (A unitVec).1 = (entry A : ℂ) := by
  have hh := real_Q hA unitVec
  rw [hA] at hh
  simpa [entry, pairing, unitVec] using hh

lemma cancelled {A : Op H} (hA : Symm A) (hj : 0 < entry A) (u : H) :
    pairing (A unitVec) (-⟪off A, u⟫_ℂ, u) = 0 := by
  have e : (A unitVec).2 = (entry A : ℂ) • off A := by
    rw [off, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hj.ne'), one_smul]
  unfold pairing
  rw [entry_eq hA, e, inner_smul_left]
  simp

/-- Completion of the square in the operator form; no matrix inverse needed. -/
theorem schur {A : Op H} (hA : Symm A) (hj : 0 < entry A) (z : ℂ) (u : H) :
    Q A (z, u) = form (entry A) (remForm A u) (off A) z u := by
  let v : ℂ × H := (-⟪off A, u⟫_ℂ, u)
  let t := z + ⟪off A, u⟫_ℂ
  have hv : (z,u) = v + t • (unitVec : ℂ × H) := by
    ext <;> simp [v, t, unitVec, add_comm, add_assoc]
  have hc : pairing (A unitVec) v = 0 := cancelled hA hj u
  have hc' : pairing (A v) unitVec = 0 := by rw [hA, ← pair_conj, hc, map_zero]
  have hsq : conj t * t = (↑(‖t‖ ^ 2) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have heq : pairing (A (z,u)) (z,u) =
      (↑(entry A * ‖t‖ ^ 2 + remForm A u) : ℂ) := by
    rw [hv, map_add, map_smul, pair_antilinear, pair_lin, pair_lin,
      hc, hc', real_Q hA, real_Q hA]
    change (↑(remForm A u) : ℂ) + t * 0 + conj t * (0 + t * ↑(entry A)) = _
    rw [mul_zero, add_zero, zero_add, ← mul_assoc, hsq, Complex.ofReal_add,
      Complex.ofReal_mul]
    ring
  unfold Q
  rw [heq, Complex.ofReal_re]
  rfl

lemma remForm_le {A : Op H} (hA : Symm A) (hj : 0 < entry A) (u : H) (z : ℂ) :
    remForm A u ≤ Q A (z,u) := by
  rw [schur hA hj, form]
  exact le_add_of_nonneg_left (mul_nonneg hj.le (sq_nonneg _))

lemma off_continuous (A : E → Op H) (hc : Continuous A)
    (hj : ∀ a, 0 < entry (A a)) : Continuous fun a => off (A a) := by
  have h1 : Continuous fun a => A a unitVec := hc.clm_apply continuous_const
  have hjc : Continuous fun a => entry (A a) := by
    unfold entry Q pairing
    exact Complex.continuous_re.comp ((h1.fst.star.mul continuous_const).add
      (h1.snd.inner (𝕜 := ℂ) continuous_const))
  exact ((Complex.continuous_ofReal.comp hjc).inv₀
    (fun a => Complex.ofReal_ne_zero.mpr (hj a).ne')).smul h1.snd

lemma vertical_bound (A : Op H) (u : H) : Q A (0, u) ≤ ‖A‖ * ‖u‖ ^ 2 := by
  simp only [Q, pairing, mul_zero, zero_add]
  apply le_trans (Complex.re_le_norm _)
  apply le_trans (norm_inner_le_norm _ _)
  have hup : ‖(A (0,u)).2‖ ≤ ‖A‖ * ‖u‖ := by
    apply le_trans (norm_snd_le _)
    simpa [max_eq_right (norm_nonneg u)] using A.le_opNorm ((0 : ℂ),u)
  exact (mul_le_mul_of_nonneg_right hup (norm_nonneg u)).trans (by rw [mul_assoc, sq])

def weight (r : ℝ) (A : Op H) := r ^ 2 * entry A

/-- Input from §§4–5. The only small-scale hypotheses concern consecutive
indices; an arbitrary gap between the two radii is allowed in the conclusion. -/
structure Family (E H : Type*) [TopologicalSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  A : ℕ → E → Op H
  cont : ∀ n, Continuous (A n)
  symm : ∀ n a, Symm (A n a)
  lower : ∀ n a p, ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ Q (A n a) p
  spectral : ∀ n a p, Q (A (n+1) a) p ≤ 4 * Q (A n a) p
  r : ℕ → ℝ
  positive : ∀ n, 0 < r n
  half : ∀ n, r (n + 1) = r n / 2
  ε : ℝ
  eps_nonneg : 0 ≤ ε
  eps_small : ε ≤ 1 / 10
  slow : ∀ n a, Real.exp (-ε) * weight (r n) (A n a) ≤ weight (r (n+1)) (A (n+1) a)
  reflected : ∀ n a u, remForm (A (n+1) a) u ≤
    weight (r n) (A n a) / weight (r (n+1)) (A (n+1) a) * remForm (A n a) u

namespace Family

variable (P : Family E H)

lemma entry_one (n : ℕ) (a : E) : 1 ≤ entry (P.A n a) := by
  simpa [entry, unitVec] using P.lower n a unitVec

lemma entry_pos (n : ℕ) (a : E) : 0 < entry (P.A n a) :=
  zero_lt_one.trans_le (P.entry_one n a)

lemma rem_nonneg (n : ℕ) (a : E) (u : H) : 0 ≤ remForm (P.A n a) u :=
  le_trans (add_nonneg (sq_nonneg _) (sq_nonneg _)) (P.lower n a _)

lemma entry_step (n : ℕ) (a : E) :
    4 * Real.exp (-P.ε) * entry (P.A n a) ≤ entry (P.A (n+1) a) := by
  have hh := P.slow n a
  rw [P.half, weight, weight] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (P.positive n))
  linarith only [hh]

lemma rem_step (n : ℕ) (a : E) (u : H) :
    remForm (P.A (n+1) a) u ≤ Real.exp P.ε * remForm (P.A n a) u := by
  apply le_trans (P.reflected n a u)
  apply mul_le_mul_of_nonneg_right _ (P.rem_nonneg n a u)
  have hp : 0 < weight (P.r (n+1)) (P.A (n+1) a) :=
    mul_pos (sq_pos_of_pos (P.positive _)) (P.entry_pos _ _)
  rw [div_le_iff₀ hp]
  have hh := P.slow n a
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hh
  exact hh

variable [CompactSpace E]

lemma uniform_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ a u, remForm (P.A 0 a) u ≤ entry (P.A 0 a) * (C * ‖u‖) ^ 2 := by
  obtain ⟨B,hB⟩ := (isCompact_univ : IsCompact (Set.univ : Set E)).exists_bound_of_continuousOn (f := P.A 0) (P.cont 0).continuousOn
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro a u
  have hBA := hB a (Set.mem_univ _)
  have hb : 0 ≤ B := (norm_nonneg _).trans hBA
  apply le_trans (remForm_le (P.symm 0 a) (P.entry_pos 0 a) u 0)
  apply le_trans (vertical_bound _ _)
  rw [mul_pow, Real.sq_sqrt hb]
  exact (mul_le_mul_of_nonneg_right hBA (sq_nonneg _)).trans
    (le_mul_of_one_le_left (mul_nonneg hb (sq_nonneg _)) (P.entry_one 0 a))

/-- Reduction of genuine operator families to the dyadic estimates above. -/
def data : Data E H where
  ε := P.ε
  eps_nonneg := P.eps_nonneg
  eps_small := P.eps_small
  j n a := entry (P.A n a)
  k n a := remForm (P.A n a)
  α n a := off (P.A n a)
  j_pos := P.entry_pos
  k_nonneg := P.rem_nonneg
  j_step := P.entry_step
  k_step := P.rem_step
  form_step := by
    intro n a z u
    rw [← schur (P.symm (n+1) a) (P.entry_pos (n+1) a),
      ← schur (P.symm n a) (P.entry_pos n a)]
    exact P.spectral n a (z,u)
  continuous_α n := off_continuous _ (P.cont n) (P.entry_pos n)
  C := P.uniform_bound.choose
  C_nonneg := P.uniform_bound.choose_spec.1
  initial := P.uniform_bound.choose_spec.2

lemma q_eq (n : ℕ) (a : E) (p : ℂ × H) : Q (P.A n a) p = P.data.J n a p.1 p.2 :=
  schur (P.symm n a) (P.entry_pos n a) p.1 p.2

/-- Comparison (6.2) for the actual operators, stated as order of forms. -/
theorem order {n m : ℕ} (hnm : n ≤ m) (a : E) (p : ℂ × H) :
    P.r m ^ 2 * Q (P.A m a) p ≤
      32 * (weight (P.r m) (P.A m a) / weight (P.r n) (P.A n a)) *
        (P.r n ^ 2 * Q (P.A n a) p) := by
  rw [P.q_eq m, P.q_eq n]
  exact P.data.compare_scaled hnm a p.1 p.2 _ _ (P.positive n)

variable [CompleteSpace H]

/-- A single bounded continuous normalized field at all radii.
The last clause is (6.3) written for any inverse image of h under J. -/
theorem field_exists : ∃ h : E → ℂ × H, Continuous h ∧
    (∃ B : ℝ, ∀ a, ‖h a‖ ≤ B) ∧ (∀ a, pairing (h a) unitVec = 1) ∧
    ∀ n a x, P.A n a x = h a → ‖pairing (h a) x‖ ≤ 32 / entry (P.A n a) := by
  refine ⟨P.data.h, P.data.continuous_h, P.data.bounded_h, P.data.h_normalized, ?_⟩
  intro n a x hx
  have hq : ∀ p, pairing (P.A n a p) p = (P.data.J n a p.1 p.2 : ℂ) :=
    fun p => by rw [real_Q (P.symm n a), P.q_eq n]
  apply le_trans (P.data.dual_inverse n a (P.A n a) hq x hx)
  exact div_le_div_of_nonneg_right (by norm_num) (P.entry_pos n a).le

omit [CompactSpace E] in
/-- The lower form bound gives invertibility. We transfer the product to
its Hilbert norm, since the default product norm is the maximum norm. -/
theorem invertible (n : ℕ) (a : E) : (P.A n a).IsInvertible := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H
  let B := e.symm.toContinuousLinearMap.comp ((P.A n a).comp e.toContinuousLinearMap)
  have hu : IsUnit B := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map B (c := 1) (by norm_num)
    intro x
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply, RCLike.inner_apply']
    simp only [NNReal.coe_one, mul_one]
    exact (P.lower n a (e x)).trans (Complex.re_le_norm (pairing (P.A n a (e x)) (e x)))
  have hb : B.IsInvertible := by
    obtain ⟨u, h⟩ := hu
    exact ⟨ContinuousLinearEquiv.ofUnit u, h⟩
  simpa only [B, ContinuousLinearMap.isInvertible_equiv_comp,
    ContinuousLinearMap.isInvertible_comp_equiv] using hb

/-- Proposition 6.1 in orthogonal block coordinates, including the
existence of the inverses and one continuous field for every dyadic radius. -/
theorem comparison_and_dual :
    (∀ n m, n ≤ m → ∀ a p, P.r m ^ 2 * Q (P.A m a) p ≤
      32 * (weight (P.r m) (P.A m a) / weight (P.r n) (P.A n a)) *
        (P.r n ^ 2 * Q (P.A n a) p)) ∧
    ∃ h : E → ℂ × H, Continuous h ∧ (∃ B : ℝ, ∀ a, ‖h a‖ ≤ B) ∧
      (∀ a, pairing (h a) unitVec = 1) ∧
      ∀ n a, (P.A n a).IsInvertible ∧
        ‖pairing (h a) ((P.A n a).inverse (h a))‖ ≤ 32 / entry (P.A n a) := by
  obtain ⟨h, hc, hb, hn, hi⟩ := P.field_exists
  refine ⟨fun _ _ hnm a p => P.order hnm a p, h, hc, hb, hn, fun n a =>
    ⟨P.invertible n a, hi n a _ ?_⟩⟩
  exact ((P.invertible n a).inverse_apply_eq.mp rfl).symm

end Family

/-! ### The spectral step, directly from the regularized equation -/

section Resolvent

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Cauchy inequality in the quadratic form of a positive operator,
tested at y − 4x. An inverse is only needed on the one right hand side. -/
lemma inverse_test (S : G →L[ℂ] G) (x y : G)
    (hs : ∀ v w, ⟪S v, w⟫_ℂ = ⟪v, S w⟫_ℂ)
    (hp : ∀ v, 0 ≤ (⟪S v, v⟫_ℂ).re) :
    8 * (⟪S x, y⟫_ℂ).re ≤ (⟪S y, y⟫_ℂ).re + 16 * (⟪S x, x⟫_ℂ).re := by
  have h := hp (y - (4 : ℂ) • x)
  have cross : (⟪S y, x⟫_ℂ).re = (⟪S x, y⟫_ℂ).re := by
    rw [hs y x, ← inner_conj_symm (S x) y, Complex.conj_re]
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right] at h
  norm_num [Complex.mul_re, Complex.mul_im] at h
  linarith only [h, cross]

def regular (Y : G →L[ℂ] G) (r : ℝ) : G →L[ℂ] G :=
  Y + (↑(r^2) : ℂ) • ContinuousLinearMap.id ℂ G

lemma regular_symm (Y : G →L[ℂ] G) (r : ℝ)
    (hs : ∀ v w, ⟪Y v, w⟫_ℂ = ⟪v, Y w⟫_ℂ) (v w : G) :
    ⟪regular Y r v, w⟫_ℂ = ⟪v, regular Y r w⟫_ℂ := by
  simp [regular, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, hs]

lemma regular_form (Y : G →L[ℂ] G) (r : ℝ) (v : G) :
    (⟪regular Y r v, v⟫_ℂ).re = (⟪Y v, v⟫_ℂ).re + r^2 * ‖v‖^2 := by
  change (⟪Y v + (↑(r^2) : ℂ) • v, v⟫_ℂ).re = _
  simp only [inner_add_left, inner_smul_left,
    Complex.conj_ofReal, Complex.add_re]
  have hv : ⟪v, v⟫_ℂ = (↑(‖v‖^2) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K v
  rw [hv, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma regular_pos (Y : G →L[ℂ] G) (r : ℝ)
    (hp : ∀ v, 0 ≤ (⟪Y v, v⟫_ℂ).re) (v : G) :
    0 ≤ (⟪regular Y r v, v⟫_ℂ).re := by
  rw [regular_form]
  exact add_nonneg (hp v) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The one-step inverse comparison for arbitrary positive symmetric Y. -/
theorem inverse_step (Y : G →L[ℂ] G) (r : ℝ) (z x y : G)
    (hs : ∀ v w, ⟪Y v, w⟫_ℂ = ⟪v, Y w⟫_ℂ)
    (hp : ∀ v, 0 ≤ (⟪Y v, v⟫_ℂ).re)
    (hx : regular Y r x = z) (hy : regular Y (r / 2) y = z) :
    (⟪z, y⟫_ℂ).re ≤ 4 * (⟪z, x⟫_ℂ).re := by
  have ht := inverse_test (regular Y r) x y (regular_symm Y r hs) (regular_pos Y r hp)
  rw [hx, regular_form] at ht
  have he := regular_form Y (r/2) y
  rw [hy] at he
  linarith only [ht, he, hp y]

/-- Form representation J = I + D* (Y + r²)⁻¹ D at one centre.
We require solutions on the range of D and use no spectral theorem. -/
structure Representation (G H : Type*) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A : ℕ → Op H) (r : ℕ → ℝ) where
  Y : G →L[ℂ] G
  D : (ℂ × H) →L[ℂ] G
  symm : ∀ v w, ⟪Y v, w⟫_ℂ = ⟪v, Y w⟫_ℂ
  pos : ∀ v, 0 ≤ (⟪Y v, v⟫_ℂ).re
  solution : ∀ n p, ∃ x, regular Y (r n) x = D p ∧
    Q (A n) p = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + (⟪D p, x⟫_ℂ).re

namespace Representation
variable {A : ℕ → Op H} {r : ℕ → ℝ} (R : Representation G H A r)
include R

theorem lower (n : ℕ) (p : ℂ × H) :
    ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ Q (A n) p := by
  obtain ⟨x, hx, hq⟩ := R.solution n p
  rw [hq, ← hx]
  exact le_add_of_nonneg_right (regular_pos R.Y _ R.pos x)

theorem spectral (n : ℕ) (p : ℂ × H) (hr : r (n+1) = r n / 2) :
    Q (A (n+1)) p ≤ 4 * Q (A n) p := by
  obtain ⟨x, hx, hq⟩ := R.solution n p
  obtain ⟨y, hy, hq'⟩ := R.solution (n+1) p
  rw [hr] at hy
  rw [hq, hq']
  linarith only [inverse_step R.Y (r n) (R.D p) x y R.symm R.pos hx hy,
    sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]

end Representation

variable [CompleteSpace G]

/-- The inverse in the regularized resolvent exists by coercivity. -/
lemma regular_invertible (Y : G →L[ℂ] G) {r : ℝ} (hr : 0 < r)
    (hp : ∀ v, 0 ≤ (⟪Y v, v⟫_ℂ).re) : (regular Y r).IsInvertible := by
  have hu : IsUnit (regular Y r) := by
    apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (regular Y r)
      (c := ⟨r^2, sq_nonneg r⟩) (show 0 < r^2 from sq_pos_of_pos hr)
    intro x
    apply le_trans _ (Complex.re_le_norm _)
    rw [regular_form]
    change ‖x‖ ^ 2 * r ^ 2 ≤ _
    rw [mul_comm]
    exact le_add_of_nonneg_left (hp x)
  obtain ⟨u, h⟩ := hu
  exact ⟨ContinuousLinearEquiv.ofUnit u, h⟩

/-- Supply the regularized-resolvent identity to obtain all one-step
operator inputs of `Family`. Only slow variation and the order estimate
for the Schur complements must then be taken from §§4–5. -/
def Family.ofResolvent
    (A : ℕ → E → Op H) (cont : ∀ n, Continuous (A n))
    (symm : ∀ n a, Symm (A n a))
    (r : ℕ → ℝ) (positive : ∀ n, 0 < r n) (half : ∀ n, r (n+1) = r n / 2)
    (Y : E → G →L[ℂ] G) (D : (ℂ × H) →L[ℂ] G)
    (ys : ∀ a v w, ⟪Y a v, w⟫_ℂ = ⟪v, Y a w⟫_ℂ)
    (yp : ∀ a v, 0 ≤ (⟪Y a v, v⟫_ℂ).re)
    (resolvent : ∀ n a p, Q (A n a) p =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 + (⟪D p, (regular (Y a) (r n)).inverse (D p)⟫_ℂ).re)
    (ε : ℝ) (eps_nonneg : 0 ≤ ε) (eps_small : ε ≤ 1 / 10)
    (slow : ∀ n a, Real.exp (-ε) * weight (r n) (A n a) ≤ weight (r (n+1)) (A (n+1) a))
    (reflected : ∀ n a u, remForm (A (n+1) a) u ≤
      weight (r n) (A n a) / weight (r (n+1)) (A (n+1) a) * remForm (A n a) u) :
    Family E H := by
  let R (a : E) : Representation G H (fun n => A n a) r :=
    { Y := Y a
      D := D
      symm := ys a
      pos := yp a
      solution := by
        intro n p
        have hi := regular_invertible (Y a) (positive n) (yp a)
        exact ⟨(regular (Y a) (r n)).inverse (D p), (hi.inverse_apply_eq.mp rfl).symm,
          resolvent n a p⟩ }
  exact
    { A := A
      cont := cont
      symm := symm
      lower := fun n a p => (R a).lower n p
      spectral := fun n a p => (R a).spectral n p (half n)
      r := r
      positive := positive
      half := half
      ε := ε
      eps_nonneg := eps_nonneg
      eps_small := eps_small
      slow := slow
      reflected := reflected }


omit [CompleteSpace G] in
/-- The opposite, unscaled comparison follows by testing the smaller
regularization on the difference of solutions. -/
lemma inverse_monotone (Y : G →L[ℂ] G) (r : ℝ) (z x y : G)
    (hs : ∀ v w, ⟪Y v, w⟫_ℂ = ⟪v, Y w⟫_ℂ)
    (hp : ∀ v, 0 ≤ (⟪Y v, v⟫_ℂ).re)
    (hx : regular Y r x = z) (hy : regular Y (r / 2) y = z) :
    (⟪z, x⟫_ℂ).re ≤ (⟪z, y⟫_ℂ).re := by
  have ht := regular_pos Y (r / 2) hp (x - y)
  have cross : (⟪regular Y (r / 2) x, y⟫_ℂ).re = (⟪z, x⟫_ℂ).re := by
    rw [regular_symm Y _ hs, hy, ← inner_conj_symm z x, Complex.conj_re]
  rw [map_sub, hy, inner_sub_left, inner_sub_right, inner_sub_right,
    Complex.sub_re, Complex.sub_re, Complex.sub_re, cross, regular_form] at ht
  have he := regular_form Y r x
  rw [hx] at he
  linarith only [ht, he, mul_nonneg (sq_nonneg r) (sq_nonneg ‖x‖)]

namespace Representation
variable {A : ℕ → Op H} {r : ℕ → ℝ} (R : Representation G H A r)
include R
omit [CompleteSpace G]

lemma monotone_step (n : ℕ) (p : ℂ × H) (hr : r (n+1) = r n / 2) :
    Q (A n) p ≤ Q (A (n+1)) p := by
  obtain ⟨x, hx, hq⟩ := R.solution n p
  obtain ⟨y, hy, hq'⟩ := R.solution (n+1) p
  rw [hr] at hy
  rw [hq, hq']
  exact add_le_add (le_refl _) (inverse_monotone R.Y (r n) (R.D p) x y R.symm R.pos hx hy)

/-- The lower order bound for Schur complements, prior to the determinant
comparison, uses only minimization of the scalar variable. -/
theorem rem_lower (n : ℕ) (u : H) (hr : r (n+1) = r n / 2) (hA : Symm (A n)) :
    remForm (A n) u ≤ remForm (A (n+1)) u := by
  have hj : 1 ≤ entry (A n) := by simpa [entry, unitVec] using R.lower n unitVec
  exact (remForm_le hA (zero_lt_one.trans_le hj) u (-⟪off (A (n+1)), u⟫_ℂ)).trans
    (R.monotone_step n _ hr)

end Representation
end Resolvent

lemma Family.entry_upper (P : Family E H) (n : ℕ) (a : E) :
    entry (P.A (n+1) a) ≤ 4 * entry (P.A n a) :=
  P.spectral n a unitVec

end Blocks
end Hyponormal.Schur
