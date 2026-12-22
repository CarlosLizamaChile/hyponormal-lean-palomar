module

public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic.Abel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# Section 9. Orthogonality to a commutant orbit

The paper uses the inner product linear in its first variable. In mathlib,
the corresponding expression for the pairing of S x with z is ⟪z, S x⟫_ℂ.
-/

open Filter
open scoped Topology InnerProductSpace InnerProduct BigOperators

noncomputable section
namespace Hyponormal.Pairing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {T S : H →L[ℂ] H} {x z : H} {a : ℂ} {r d : ℝ}

def shift (T : H →L[ℂ] H) (a : ℂ) : H →L[ℂ] H :=
  a • ContinuousLinearMap.id ℂ H - T

@[simp] lemma shift_apply (T : H →L[ℂ] H) (a : ℂ) (x : H) :
    shift T a x = a • x - T x := rfl

lemma commute_shift (h : Commute S T) (a : ℂ) (u : H) :
    S (shift T a u) = shift T a (S u) := by
  have hST : S (T u) = T (S u) := congrArg (fun R : H →L[ℂ] H => R u) h.eq
  simp only [shift_apply, map_sub, map_smul, hST]

/-- The two bounds on the minimizing decomposition that suffice in §9. -/
def Trial (T : H →L[ℂ] H) (a : ℂ) (r : ℝ) (x : H) (d : ℝ) : Prop :=
  ∃ w u : H, x = w + shift T a u ∧ ‖w‖ ≤ d ∧ r * ‖u‖ ≤ d

lemma trial_of_energy {u : H} (hd : 0 ≤ d)
    (h : ‖x - shift T a u‖ ^ 2 + r ^ 2 * ‖u‖ ^ 2 ≤ d ^ 2) :
    Trial T a r x d := by
  refine ⟨x - shift T a u, u, sub_add_cancel _ _ |>.symm, ?_, ?_⟩
  · nlinarith [sq_nonneg (r * ‖u‖)]
  · nlinarith [sq_nonneg ‖x - shift T a u‖]

lemma Trial.mono {d' : ℝ} (h : Trial T a r x d) (hh : d ≤ d') :
    Trial T a r x d' := by
  obtain ⟨w,u,he,hw,hu⟩ := h
  exact ⟨w,u,he,hw.trans hh,hu.trans hh⟩

variable [CompleteSpace H]

/-- Equation (9.5), including the commutation with the translate. -/
theorem pairing_bound (hST : Commute S T) (hr : 0 < r) (hx : Trial T a r x d) (z : H) :
    ‖⟪z, S x⟫_ℂ‖ ≤ ‖S‖ * d * (‖z‖ + r⁻¹ * ‖((shift T a)†) z‖) := by
  obtain ⟨w,u,he,hw,hu⟩ := hx
  have hu' : ‖u‖ ≤ r⁻¹ * d := (le_inv_mul_iff₀ hr).mpr hu
  rw [he, map_add, commute_shift hST, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left (shift T a)]
  calc
    _ ≤ ‖⟪z, S w⟫_ℂ‖ + ‖⟪((shift T a)†) z, S u⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖z‖ * (‖S‖ * d) + ‖((shift T a)†) z‖ * (‖S‖ * (r⁻¹ * d)) := by
      apply add_le_add
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((S.le_opNorm w).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) (norm_nonneg _))
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((S.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu' (norm_nonneg _))) (norm_nonneg _))
    _ = _ := by ring

/-- The local information at a single square. The zero branch handles empty squares. -/
def SquareData (T : H →L[ℂ] H) (x z : H) (d B : ℝ) : Prop :=
  z = 0 ∨ ∃ (a : ℂ) (r : ℝ), 0 < r ∧ Trial T a r x d ∧ ‖z‖ ≤ B ∧
    ‖((shift T a)†) z‖ ≤ Real.sqrt 2 * r * B

theorem square_bound {B : ℝ} (hST : Commute S T) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (h : SquareData T x z d B) :
    ‖⟪z,S x⟫_ℂ‖ ≤ (1 + Real.sqrt 2) * ‖S‖ * d * B := by
  rcases h with rfl | ⟨a,r,hr,hx,hz,ha⟩
  · rw [inner_zero_left, norm_zero]
    positivity
  have ha' : r⁻¹ * ‖((shift T a)†) z‖ ≤ Real.sqrt 2 * B := by
    rw [inv_mul_le_iff₀ hr]
    exact ha.trans_eq (by ring)
  calc
    _ ≤ _ := pairing_bound hST hr hx z
    _ ≤ ‖S‖ * d * (B + Real.sqrt 2 * B) :=
      mul_le_mul_of_nonneg_left (add_le_add hz ha') (by positivity)
    _ = _ := by ring

/-- The arithmetic mean, with the normalization used in the manuscript. -/
def mean {N : ℕ} (Z : Fin N → H) : H := (N : ℝ)⁻¹ • ∑ i, Z i

omit [CompleteSpace H] in
theorem mean_bound {N : ℕ} (hN : 0 < N) (Z : Fin N → H) {B : ℝ}
    (h : ∀ i, ‖⟪Z i,x⟫_ℂ‖ ≤ B) :
    ‖⟪mean Z,x⟫_ℂ‖ ≤ B := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mean, inner_smul_left_eq_smul, sum_inner, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹), inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

theorem level_bound {N : ℕ} (hN : 0 < N) (Z : Fin N → H) (hST : Commute S T)
    {ρ L A B : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (n : ℕ) (h : ∀ i, SquareData T x (Z i) (ρ ^ n * A) (B * L ^ n)) :
    ‖⟪mean Z,S x⟫_ℂ‖ ≤ (1 + Real.sqrt 2) * ‖S‖ * A * B * (ρ * L)^n := by
  apply mean_bound hN
  intro i
  refine (square_bound hST (by positivity) (by positivity) (h i)).trans_eq ?_
  rw [mul_pow]
  ring

/-- The limit is simultaneous for every member of the commutant.
    Neither of the sequences depends on the choice of S. -/
theorem orthogonal_limit {M : ℕ} (hM : 0 < M) (v : ℕ → H)
    (Z : (n : ℕ) → Fin (M ^ n) → H) {vlim y : H}
    (hv : Tendsto v atTop (𝓝 vlim)) (hy : Tendsto (fun n => mean (Z n)) atTop (𝓝 y))
    {ρ L A B : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hlt : ρ * L < 1)
    (h : ∀ n i, SquareData T (v n) (Z n i) (ρ ^ n * A) (B * L ^ n)) :
    ∀ S : H →L[ℂ] H, Commute S T → ⟪y,S vlim⟫_ℂ = 0 := by
  intro S hST
  have hSv : Tendsto (fun n => S (v n)) atTop (𝓝 (S vlim)) :=
    (S.continuous.tendsto _).comp hv
  have hz : Tendsto (fun n => ⟪mean (Z n), S (v n)⟫_ℂ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hρ hL) hlt
    have hupper := hp.const_mul ((1 + Real.sqrt 2) * ‖S‖ * A * B)
    rw [mul_zero] at hupper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => norm_nonneg _) (fun n => level_bound (pow_pos hM n) (Z n) hST hρ hL hA hB n (h n))
  exact tendsto_nhds_unique (hy.inner hSv) hz


/-- d n denotes the paper's d_(n+1). -/
lemma decay_iterate {e : ℕ → ℝ} {ρ A : ℝ} (hρ : 0 ≤ ρ) (h0 : e 0 ≤ A)
    (hs : ∀ n, e (n+1) ≤ ρ * e n) (n : ℕ) : e n ≤ ρ ^ n * A := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    refine (hs n).trans ((mul_le_mul_of_nonneg_left ih hρ).trans_eq ?_)
    rw [pow_succ]
    ring

lemma tree_sum_bound {E : Type*} [NormedAddCommGroup E] {M : ℕ} {C A ρ : ℝ}
    {e : ℕ → ℝ} (hρ : 0 ≤ ρ) (h0 : e 0 ≤ A)
    (hs : ∀ n, e (n+1) ≤ ρ * e n) (hC : 0 ≤ C) (n : ℕ)
    (g : Fin (M^(n+1)) → E) (hg : ∀ i, ‖g i‖ ≤ C * e n) :
    ‖∑ i, g i‖ ≤ C * M * A * ((M : ℝ) * ρ)^n := by
  calc
    _ ≤ ∑ i, ‖g i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (M^(n+1)), C * (ρ ^ n * A) := Finset.sum_le_sum fun i _ =>
      (hg i).trans (mul_le_mul_of_nonneg_left (decay_iterate hρ h0 hs n) hC)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_mul, pow_succ, mul_pow]
      ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Equations (9.3) and (9.4) in metric form. Unused correction slots can be filled
    with zeroes. The small initial side length guarantees that the limit survives. -/
theorem correction_limit {M : ℕ} {ρ δ ℓ : ℝ} {ξ : H} (D : F →L[ℂ] H)
    (v : ℕ → H) (g : (n : ℕ) → Fin (M^(n+1)) → H) (e : ℕ → ℝ)
    (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hℓ : 0 ≤ ℓ) (hMρ : (M : ℝ) * ρ < 1 / 2)
    (hinit : 8 * δ * M * ℓ * ‖ξ‖ < ‖(D†) ξ‖)
    (hv0 : v 0 = ξ) (he0 : e 0 ≤ ‖ξ‖) (hs : ∀ n, e (n+1) ≤ ρ * e n)
    (hv : ∀ n, v n - v (n+1) = ∑ i, g n i)
    (hg : ∀ n i, ‖g n i‖ ≤ 5 * e n) (hD : ∀ n i, ‖(D†) (g n i)‖ ≤ 2 * δ * ℓ * e n) :
    ∃ x : H, Tendsto v atTop (𝓝 x) ∧ dist ((D†) ξ) ((D†) x) ≤
      2 * δ * ℓ * M * ‖ξ‖ / (1 - M * ρ) ∧ (D†) x ≠ 0 ∧ x ≠ 0 := by
  have hr : (M : ℝ) * ρ < 1 := by linarith
  have hd : ∀ n, dist (v n) (v (n+1)) ≤ 5 * M * ‖ξ‖ * ((M : ℝ) * ρ)^n := by
    intro n
    rw [dist_eq_norm, hv]
    exact tree_sum_bound hρ he0 hs (by norm_num) n (g n) (hg n)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr hd)
  have hdd : ∀ n, dist ((D†) (v n)) ((D†) (v (n+1))) ≤
      2 * δ * ℓ * M * ‖ξ‖ * ((M : ℝ) * ρ)^n := by
    intro n
    rw [dist_eq_norm, ← map_sub, hv, map_sum]
    exact tree_sum_bound hρ he0 hs (by positivity) n (fun i => (D†) (g n i)) (hD n)
  have hDx : Tendsto (fun n => (D†) (v n)) atTop (𝓝 ((D†) x)) :=
    ((D†).continuous.tendsto _).comp hx
  have hdist := dist_le_of_le_geometric_of_tendsto₀ _ _ hr hdd hDx
  rw [hv0] at hdist
  have hsmall : 2 * δ * ℓ * M * ‖ξ‖ / (1 - M * ρ) < ‖(D†) ξ‖ / 2 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 - (M : ℝ) * ρ)).mpr
    have hm := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) / 2 ≤ 1 - M * ρ by linarith) (norm_nonneg ((D†) ξ))
    linarith
  have hne : (D†) x ≠ 0 := by
    intro hzero
    rw [hzero, dist_zero_right] at hdist
    linarith [norm_nonneg ((D†) ξ)]
  refine ⟨x,hx,hdist,hne,?_⟩
  intro hzero
  exact hne (by rw [hzero, map_zero])

/-- Combine the surviving correction limit and the selected averages. The
    quantitative inputs refer only to individual squares and their corrections.
    There is no assumption on pairings with commuting operators. -/
theorem commutant_witnesses {M : ℕ} {ρ δ ℓ L B : ℝ} {ξ y : H} (D : F →L[ℂ] H)
    (v : ℕ → H) (g : (n : ℕ) → Fin (M^(n+1)) → H) (e : ℕ → ℝ)
    (Z : (n : ℕ) → Fin (M ^ n) → H)
    (hM : 0 < M) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) (hℓ : 0 ≤ ℓ)
    (hMρ : (M : ℝ) * ρ < 1 / 2) (hL : 0 ≤ L) (hB : 0 ≤ B) (hlt : ρ * L < 1)
    (hinit : 8 * δ * M * ℓ * ‖ξ‖ < ‖(D†) ξ‖)
    (hv0 : v 0 = ξ) (he0 : e 0 ≤ ‖ξ‖) (hs : ∀ n, e (n+1) ≤ ρ * e n)
    (hv : ∀ n, v n - v (n+1) = ∑ i, g n i)
    (hg : ∀ n i, ‖g n i‖ ≤ 5 * e n) (hD : ∀ n i, ‖(D†) (g n i)‖ ≤ 2 * δ * ℓ * e n)
    (hy : Tendsto (fun n => mean (Z n)) atTop (𝓝 y)) (hyξ : 0 < (⟪y,ξ⟫_ℂ).re)
    (hZ0 : ∀ i, SquareData T ξ (Z 0 i) ‖ξ‖ B)
    (hZ : ∀ n i, SquareData T (v (n+1)) (Z (n+1) i) (ρ * e n) (B * L^(n+1))) :
    ∃ x : H, x ≠ 0 ∧ y ≠ 0 ∧ ∀ S : H →L[ℂ] H, Commute S T → ⟪y,S x⟫_ℂ = 0 := by
  obtain ⟨x,hx,_,_,hne⟩ := correction_limit D v g e hρ hδ hℓ hMρ hinit hv0 he0 hs hv hg hD
  have hyne : y ≠ 0 := by
    intro h
    simp [h] at hyξ
  refine ⟨x,hne,hyne,orthogonal_limit hM v Z hx hy hρ hL (norm_nonneg ξ) hB hlt ?_⟩
  intro n i
  cases n with
  | zero => simpa [hv0] using hZ0 i
  | succ n =>
    rcases hZ n i with hz | ⟨a,r,hr,ht,hz,ha⟩
    · exact Or.inl hz
    refine Or.inr ⟨a,r,hr,ht.mono ?_,hz,ha⟩
    refine (mul_le_mul_of_nonneg_left (decay_iterate hρ he0 hs n) hρ).trans_eq ?_
    rw [pow_succ]
    ring


section Decay
omit [CompleteSpace H]

/-- An explicit (slightly stronger) way to bound the least-squares error. -/
def SmallTrial (T : H →L[ℂ] H) (a : ℂ) (r : ℝ) (x : H) (d : ℝ) : Prop :=
  ∃ u : H, ‖x - shift T a u‖ + r * ‖u‖ ≤ d

lemma SmallTrial.energy (ht : 0 ≤ r) (h : SmallTrial T a r x d) :
    ∃ u : H, ‖x - shift T a u‖ ^ 2 + r ^ 2 * ‖u‖ ^ 2 ≤ d ^ 2 := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,?_⟩
  have hsq := pow_le_pow_left₀ (by positivity) hu 2
  nlinarith [mul_nonneg (norm_nonneg (x - shift T a u)) (mul_nonneg ht (norm_nonneg u))]

lemma SmallTrial.toTrial (ht : 0 ≤ r) (h : SmallTrial T a r x d) : Trial T a r x d := by
  obtain ⟨u,hu⟩ := h
  exact ⟨_,u,(sub_add_cancel x (shift T a u)).symm,
    (le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg u))).trans hu,
    (le_add_of_nonneg_left (norm_nonneg _)).trans hu⟩

lemma SmallTrial.mono {c : ℝ} (h : SmallTrial T a r x d) (hc : d ≤ c) :
    SmallTrial T a r x c := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,hu.trans hc⟩

lemma SmallTrial.sub {y : H} {c : ℝ} (hr : 0 ≤ r)
    (hx : SmallTrial T a r x d) (hy : SmallTrial T a r y c) :
    SmallTrial T a r (x-y) (d+c) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨u-v,?_⟩
  rw [map_sub, show x-y-(shift T a u - shift T a v) = (x-shift T a u)-(y-shift T a v) by abel]
  linarith [norm_sub_le (x-shift T a u) (y-shift T a v),
    mul_le_mul_of_nonneg_left (norm_sub_le u v) hr]

lemma smallTrial_sum {ι : Type*} (s : Finset ι) (f : ι → H) (b : ι → ℝ)
    (hr : 0 ≤ r) (h : ∀ i ∈ s, SmallTrial T a r (f i) (b i)) :
    SmallTrial T a r (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,hu⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨v,hv⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨u+v,?_⟩
    rw [map_add, show f i + (∑ j ∈ s, f j) - (shift T a u + shift T a v) =
      (f i - shift T a u) + ((∑ j ∈ s, f j) - shift T a v) by abel]
    linarith [norm_add_le (f i - shift T a u) ((∑ j ∈ s, f j) - shift T a v),
      mul_le_mul_of_nonneg_left (norm_add_le u v) hr]

/-- The local correction at S. Here the bound 2 on the diameter of the unit
    square allows arbitrary choices of its centre. -/
theorem local_decay {b : ℂ} {t β : ℝ} {u g : H}
    (hβ : 0 ≤ β) (hd : 0 ≤ d) (hnear : ‖a-b‖ ≤ 2 * β * r) (ht : t ≤ β * r)
    (he : x-g = shift T a u) (hu : r * ‖u‖ ≤ 5*d) :
    SmallTrial T b t (x-g) (28 * β * d) := by
  refine ⟨u,?_⟩
  rw [he, shift_apply, shift_apply, sub_sub_sub_cancel_right, ← sub_smul, norm_smul]
  have hwu := mul_le_mul_of_nonneg_right hnear (norm_nonneg u)
  have htu := mul_le_mul_of_nonneg_right ht (norm_nonneg u)
  have hbu := mul_le_mul_of_nonneg_left hu hβ
  linarith [mul_nonneg hβ hd]

/-- The effect at b of a correction at a. The explicit trial is
    u=(b-a)⁻¹ • g. The two real inputs R and t are controlled by the parent side. -/
theorem remote_decay {b : ℂ} {t R ℓ q α : ℝ} {g : H}
    (hq : 0 < q) (hℓ : 0 < ℓ) (hα : 0 ≤ α) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hsep : ℓ / (2*q) ≤ ‖b-a‖) (hR : R ≤ α * ℓ) (htt : t ≤ α * ℓ)
    (hg : ‖g‖ ≤ 5*d) (ha : ‖shift T a g‖ ≤ 7*R*d) :
    SmallTrial T b t g (28*q*α*d) := by
  have hpos : 0 < ‖b-a‖ := lt_of_lt_of_le (by positivity) hsep
  have hne : b-a ≠ 0 := norm_pos_iff.mp hpos
  have he : g - shift T b ((b-a)⁻¹ • g) = (b-a)⁻¹ • (-shift T a g) := by
    rw [map_smul, sub_eq_iff_eq_add, ← smul_add, shift_apply, shift_apply,
      show -(a • g - T g) + (b • g - T g) = (b-a) • g by rw [sub_smul]; abel,
      inv_smul_smul₀ hne]
  refine ⟨(b-a)⁻¹ • g,?_⟩
  rw [he, norm_smul, norm_smul, norm_neg, norm_inv, mul_left_comm t, ← mul_add,
      inv_mul_le_iff₀ hpos]
  have h1 := mul_le_mul_of_nonneg_right hR hd
  have h2 := mul_le_mul_of_nonneg_right htt hd
  have h3 := mul_le_mul_of_nonneg_left hg ht
  have h4 := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (by positivity : 0 < 2*q)).mp hsep) (mul_nonneg hα hd)
  linarith [show 0 ≤ α * ℓ * d by positivity]


/-- Geometric sum over last common ancestors. A group labelled k contains at
    most M^(k+1) indices. This estimate does not require equal square sizes. -/
theorem ancestor_sum {ι : Type*} (s : Finset ι) (k : ι → ℕ) {n M : ℕ} {C l : ℝ}
    (hf : ∀ i ∈ s, k i < n)
    (hc : ∀ j < n, (s.filter fun i => k i = j).card ≤ M^(j+1))
    (hC : 0 ≤ C) (hl : 0 ≤ l) (hMl : (M : ℝ) * l < 1) :
    ∑ i ∈ s, C * l ^ k i ≤ C * M / (1 - M*l) := by
  have hmaps : ∀ i ∈ s, k i ∈ Finset.range n := fun i hi => Finset.mem_range.mpr (hf i hi)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i => C * l ^ k i)]
  calc
    _ ≤ ∑ j ∈ Finset.range n, C * M * ((M : ℝ)*l)^j := by
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        _ = ∑ _i ∈ s.filter (fun i => k i = j), C * l ^ j := by
          exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = ((s.filter fun i => k i = j).card : ℝ) * (C * l ^ j) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ)^(j+1) * (C * l ^ j) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hc j (Finset.mem_range.mp hj)
        _ = _ := by rw [pow_succ,mul_pow]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, le_div_iff₀ (sub_pos.mpr hMl), mul_assoc, geom_sum_mul_neg]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

def rate (q : ℝ) (M : ℕ) (β δ l : ℝ) : ℝ :=
  28 * (β + q * M * δ / (1 - M * l))

/-- Lemma 9.1. The contributions from other squares are indexed by the
    distance k+1 back to the last common ancestor. -/
theorem decay {ι : Type*} [Fintype ι] [DecidableEq ι] {n M : ℕ} {q β δ l : ℝ}
    (g : ι → H) (i : ι) (k : ι → ℕ)
    (hf : ∀ j ≠ i, k j < n)
    (hc : ∀ j < n, ((Finset.univ.erase i).filter fun u => k u = j).card ≤ M^(j+1))
    (hq : 0 < q) (hδ : 0 ≤ δ) (hl : 0 ≤ l) (hMl : (M : ℝ) * l < 1)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hlocal : SmallTrial T a r (x - g i) (28 * β * d))
    (hfar : ∀ j ≠ i, SmallTrial T a r (g j) (28 * q * (δ * l ^ k j) * d)) :
    SmallTrial T a r (x - ∑ j, g j) (rate q M β δ l * d) := by
  have he : x - ∑ j, g j = x - g i - ∑ j ∈ Finset.univ.erase i, g j := by
    rw [← Finset.univ.add_sum_erase g (Finset.mem_univ i), sub_add_eq_sub_sub]
  rw [he]
  let C := 28 * q * δ * d
  have hsum := smallTrial_sum (Finset.univ.erase i) g (fun j => C * l ^ k j) hr
    (fun j hj => (hfar j (Finset.mem_erase.mp hj).1).mono (by dsimp [C]; exact le_of_eq (by ring)))
  have hbound := ancestor_sum (Finset.univ.erase i) k
    (fun j hj => hf j (Finset.mem_erase.mp hj).1) hc (by dsimp [C]; positivity : 0 ≤ C) hl hMl
  refine (hlocal.sub hr (hsum.mono hbound)).mono (le_of_eq ?_)
  dsimp only [C,rate]
  ring
end Decay

/-- Exact numerical checks at the parameters of §8. -/
theorem rates :
    let M : ℕ := 128 ^ 2
    let δ : ℝ := ((M : ℝ)^5)⁻¹
    let ρ := rate 128 M δ δ (δ*δ)
    0 ≤ ρ ∧ (M : ℝ) * (δ * δ) < 1 ∧ (M : ℝ) * ρ < 1/2 ∧ ρ * Real.sqrt 2048 < 1/2 := by
  have hs : Real.sqrt 2048 ≤ 46 := by
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  dsimp only
  have hl : 0 ≤ rate 128 (128 ^ 2) ((((128 ^ 2 : ℕ) : ℝ)^5)⁻¹)
      ((((128 ^ 2 : ℕ) : ℝ)^5)⁻¹) (((((128 ^ 2 : ℕ) : ℝ)^5)⁻¹) * ((((128 ^ 2 : ℕ) : ℝ)^5)⁻¹)) := by
    norm_num [rate]
  refine ⟨hl,by norm_num,by norm_num [rate],?_⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs hl) (by norm_num [rate])

end Hyponormal.Pairing
