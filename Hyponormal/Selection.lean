module

public import Mathlib.Algebra.Group.Fin.Basic
public import Hyponormal.Correction
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.UniformSpace.Dini
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Finite grids and survival of the adjoint limit (Proposition 8.2)

We use real Hilbert spaces, including the underlying real Hilbert space of a
complex space. The real part of the distinguished pairing suffices.

The proof chooses the translations one parent at a time by minimizing a
linear functional. This deterministic form of conditional expectation avoids
both a product probability space and a choice of an infinite random path.
The finite options are labelled by natural numbers. Each contribution is
already divided by the number of parents at that level.
-/

open Filter Finset
open scoped InnerProductSpace Topology

namespace Hyponormal.Selection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite list of possible contributions from one parent, with its
probability weights, its barycentre and a common norm bound. -/
structure Options (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : ℝ) where
  indices : Finset ℕ
  p : ℕ → ℝ
  V : ℕ → H
  z : H
  nonneg : ∀ j ∈ indices, 0 ≤ p j
  total : ∑ j ∈ indices, p j = 1
  mean : ∑ j ∈ indices, p j • V j = z
  bound : ∀ j ∈ indices, ‖V j‖ ≤ B

variable {B : ℝ}

/-- Minimize the cross term. This is the one-parent variance estimate
with an arbitrary initial displacement, in deterministic form. -/
theorem one_parent (o : Options H B) (d : H) :
    ∃ j ∈ o.indices, ‖d + (o.V j - o.z)‖ ^ 2 ≤ ‖d‖ ^ 2 + B ^ 2 := by
  have hne : o.indices.Nonempty := by
    by_contra h
    have hzero := o.total
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hzero
    exact zero_ne_one hzero
  obtain ⟨j, hj, hmin⟩ :=
    o.indices.exists_min_image (fun i => ⟪d - o.z, o.V i⟫_ℝ) hne
  have hcross : ⟪d - o.z, o.V j⟫_ℝ ≤ ⟪d - o.z, o.z⟫_ℝ := by
    calc
      _ = ∑ i ∈ o.indices, o.p i * ⟪d - o.z, o.V j⟫_ℝ := by
        rw [← Finset.sum_mul, o.total, one_mul]
      _ ≤ ∑ i ∈ o.indices, o.p i * ⟪d - o.z, o.V i⟫_ℝ :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmin i hi) (o.nonneg i hi)
      _ = ⟪d - o.z, ∑ i ∈ o.indices, o.p i • o.V i⟫_ℝ := by
        simp only [inner_sum, real_inner_smul_right]
      _ = _ := by rw [o.mean]
  refine ⟨j, hj, ?_⟩
  have hv : ‖o.V j‖ ^ 2 ≤ B ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (o.bound j hj) _
  have he := norm_add_sq_real (d - o.z) o.z
  rw [sub_add_cancel] at he
  rw [show d + (o.V j - o.z) = (d - o.z) + o.V j by abel, norm_add_sq_real]
  linarith only [hcross, hv, he, sq_nonneg ‖o.z‖]

/-- The accumulated squared error increases by at most one squared bound
per parent. No independence of points in a single grid is required. -/
theorem finite_parents {ι : Type*} (o : ι → Options H B) (d : H) (s : Finset ι) :
    ∃ f : ι → ℕ, (∀ i ∈ s, f i ∈ (o i).indices) ∧
      ‖d + ∑ i ∈ s, ((o i).V (f i) - (o i).z)‖ ^ 2 ≤ ‖d‖ ^ 2 + s.card * B ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f, hf, hsum⟩ := ih
    obtain ⟨j, hj, hjd⟩ :=
      one_parent (o i) (d + ∑ k ∈ s, ((o k).V (f k) - (o k).z))
    let g := Function.update f i j
    have hgi : g i = j := by simp [g]
    have hgs : ∀ k ∈ s, g k = f k := by
      intro k hk
      have hki : k ≠ i := by rintro rfl; exact hi hk
      simp [g, hki]
    refine ⟨g, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with h | h
      · subst k
        rwa [hgi]
      · rw [hgs k h]
        exact hf k h
    · have hrest : ∑ k ∈ s, ((o k).V (g k) - (o k).z) =
          ∑ k ∈ s, ((o k).V (f k) - (o k).z) := by
        exact Finset.sum_congr rfl (fun k hk => by rw [hgs k hk])
      rw [Finset.sum_insert hi, hgi, hrest, add_comm ((o i).V j - (o i).z),
        ← add_assoc, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [hjd, hsum]

/-- Completing a square converts the displaced variance bound into the
exact one-step lower bound needed to preserve the pairing. -/
theorem score (ξ Δ : H) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (h : ‖-(σ / ν) • ξ + Δ‖ ^ 2 ≤ ‖-(σ / ν) • ξ‖ ^ 2 + σ ^ 2) :
    ν * ‖Δ‖ ≤ ⟪ξ, Δ⟫_ℝ + ν * σ := by
  rw [norm_add_sq_real, real_inner_smul_left] at h
  have h1 : 2 * σ * ‖Δ‖ ≤ 2 * (σ / ν) * ⟪ξ, Δ⟫_ℝ + 2 * σ ^ 2 := by
    linarith only [h, sq_nonneg (‖Δ‖ - σ)]
  have h2 := mul_le_mul_of_nonneg_left h1 hν.le
  have hc : ν * (σ / ν) = σ := by field_simp
  apply le_of_mul_le_mul_left _ hσ
  linarith only [h2, congrArg (fun t : ℝ => t * ⟪ξ, Δ⟫_ℝ) hc]

variable {A : Type*}

/-- At a fixed level, any combination of choices in distinct parents is an
allowed refinement. The predicate R records the actual combinatorial relation,
including any geometric constraints. -/
def Refinable (W : A → H) (a : A) (R : A → Prop) (N : ℕ) (B : ℝ) : Prop :=
  ∃ o : Fin N → Options H B, W a = ∑ i, (o i).z ∧
    ∀ f : Fin N → ℕ, (∀ i, f i ∈ (o i).indices) →
      ∃ b, R b ∧ W b = ∑ i, (o i).V (f i)

/-- Select a whole generation, using the square-sum budget of the parents. -/
theorem choose_level {W : A → H} {a : A} {R : A → Prop} {N : ℕ}
    (h : Refinable W a R N B) (ξ : H) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hB : (N : ℝ) * B ^ 2 ≤ σ ^ 2) :
    ∃ b, R b ∧ ν * ‖W b - W a‖ ≤ ⟪ξ, W b⟫_ℝ - ⟪ξ, W a⟫_ℝ + ν * σ := by
  obtain ⟨o, ha, hab⟩ := h
  obtain ⟨f, hf, hsq⟩ := finite_parents o (-(σ / ν) • ξ) Finset.univ
  obtain ⟨b, hb, hw⟩ := hab f (fun i => hf i (Finset.mem_univ _))
  rw [Finset.sum_sub_distrib, ← hw, ← ha, Finset.card_univ, Fintype.card_fin] at hsq
  refine ⟨b, hb, ?_⟩
  rw [← inner_sub_right]
  exact score ξ _ hν hσ (hsq.trans (add_le_add_right hB _))

section
variable [CompleteSpace H]

/-- The selection argument for arbitrary finite levels. The budget is
`N n * (B n)^2 ≤ (K * r^n)^2`. The upper bound on the pairing is required
only on admissible states. The states themselves are retained in the result
so the *same* tree can be used for the corrections in Section 9. -/
theorem selection (W : A → H) (ξ : H) (root : A)
    (good : ℕ → A → Prop) (next : ℕ → A → A → Prop)
    (N : ℕ → ℕ) (bound : ℕ → ℝ) {K r : ℝ}
    (hK : 0 < K) (hr : 0 < r) (hr1 : r < 1)
    (hbudget : ∀ n : ℕ, (N n : ℝ) * bound n ^ 2 ≤ (K * r ^ n) ^ 2)
    (hroot : good 0 root) (hpos : 0 < ⟪ξ, W root⟫_ℝ)
    (hcap : ∀ n a, good n a → ⟪ξ, W a⟫_ℝ ≤ 1)
    (hlevel : ∀ n a, good n a →
      Refinable W a (fun b => good (n+1) b ∧ next n a b) (N n) (bound n)) :
    ∃ (path : ℕ → A) (y : H), path 0 = root ∧
      (∀ n, good n (path n) ∧ next n (path n) (path (n+1))) ∧
      Summable (fun n => ‖W (path (n+1)) - W (path n)‖) ∧
      Tendsto (fun n => W (path n)) atTop (𝓝 y) ∧
      ⟪ξ, W root⟫_ℝ / 2 ≤ ⟪ξ, y⟫_ℝ ∧ y ≠ 0 := by
  classical
  let c := ⟪ξ, W root⟫_ℝ / 2
  have hc : 0 < c := by unfold c; positivity
  let ν := c * (1 - r) / K
  have hν : 0 < ν := div_pos (mul_pos hc (sub_pos.mpr hr1)) hK
  have step : ∀ n a, ∃ b, good n a → (good (n+1) b ∧ next n a b) ∧
        ν * ‖W b - W a‖ ≤ ⟪ξ, W b⟫_ℝ - ⟪ξ, W a⟫_ℝ + ν * (K * r ^ n) := by
    intro n a
    by_cases ha : good n a
    · obtain ⟨b, hb⟩ := choose_level (hlevel n a ha) ξ hν
        (mul_pos hK (pow_pos hr n)) (hbudget n)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨root, fun h => (ha h).elim⟩
  let path : ℕ → A := Nat.rec root (fun n a => Classical.choose (step n a))
  have hstart : path 0 = root := rfl
  have hstep (n : ℕ) := Classical.choose_spec (step n (path n))
  have hg (n : ℕ) : good n (path n) := by
    induction n with
    | zero => exact hroot
    | succ n ih => exact ((hstep n ih).1).1
  let t := fun n : ℕ => ‖W (path (n+1)) - W (path n)‖
  have ht (n : ℕ) : 0 ≤ t n := norm_nonneg _
  have reserve (n : ℕ) :
      c + c * r ^ n + ν * (∑ k ∈ Finset.range n, t k) ≤ ⟪ξ, W (path n)⟫_ℝ := by
    induction n with
    | zero =>
      simp only [hstart, pow_zero, mul_one, range_zero, sum_empty, mul_zero, add_zero]
      unfold c
      linarith
    | succ n ih =>
      have hnext : ν * t n ≤
          ⟪ξ, W (path (n+1))⟫_ℝ - ⟪ξ, W (path n)⟫_ℝ + ν * (K * r ^ n) :=
        (hstep n (hg n)).2
      have hbudget' : ν * (K * r ^ n) = c * r ^ n - c * r ^ (n+1) := by
        unfold ν
        rw [pow_succ]
        field_simp
      rw [Finset.sum_range_succ]
      linarith only [ih, hnext, hbudget']
  have lower (n : ℕ) : c + ν * (∑ k ∈ Finset.range n, t k) ≤ ⟪ξ, W (path n)⟫_ℝ := by
    linarith only [reserve n, mul_nonneg hc.le (pow_nonneg hr.le n)]
  have hs : Summable t := by
    apply summable_of_sum_range_le (c := 1 / ν) ht
    intro n
    apply (le_div_iff₀ hν).mpr
    linarith only [lower n, hcap n _ (hg n), hc]
  have hdist : Summable (fun n : ℕ => dist (W (path n)) (W (path n.succ))) := by
    simpa only [dist_eq_norm, norm_sub_rev (W (path _)) (W (path (Nat.succ _)))] using hs
  have hC : CauchySeq (fun n => W (path n)) := cauchySeq_of_summable_dist hdist
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hC
  have hlim : Tendsto (fun n => ⟪ξ, W (path n)⟫_ℝ) atTop (𝓝 ⟪ξ, y⟫_ℝ) :=
    tendsto_const_nhds.inner hy
  have hypos : c ≤ ⟪ξ, y⟫_ℝ := by
    apply ge_of_tendsto' hlim
    intro n
    have ht' : 0 ≤ ∑ k ∈ Finset.range n, t k := sum_nonneg fun k _ => ht k
    linarith only [lower n, mul_nonneg hν.le ht']
  refine ⟨path, y, hstart, fun n => ⟨hg n, (hstep n (hg n)).1.2⟩, hs, hy, hypos, ?_⟩
  intro he
  rw [he, inner_zero_right] at hypos
  exact (not_le.mpr hc) hypos

end

/-! ## The finite translation model

Split each stopped piece into cells of the finest common size. As each
coordinate of a grid point is dyadic, adding that grid point modulo the
parent permutes the cells. Different grid points use the *same* translation
index. `tile` sends a cell to the stopped piece containing it. In particular
repeated values of `tile` account for areas, not the number of pieces.
-/

variable {Q : Type*} {M : ℕ}

/-- Finite cell representation of translations within each parent. -/
structure Grid (Q : Type*) (M : ℕ) where
  cells : Q → Finset ℕ
  nonempty : ∀ a, (cells a).Nonempty
  tile : Q → ℕ → Q
  shift : Q → Fin M → ℕ → ℕ
  perm : ∀ a j, Set.BijOn (shift a j) (cells a : Set ℕ) (cells a : Set ℕ)

namespace Grid

variable (g : Grid Q M) (Z : Q → H)

/-- A shift k selects one child at every grid point j. -/
def child (a : Q) (k : ℕ) (j : Fin M) := g.tile a (g.shift a j k)

/-- The sum over all cells is exactly the area-weighted consistency relation. -/
def Consistent : Prop :=
  ∀ a, ∑ k ∈ g.cells a, Z (g.tile a k) = ((g.cells a).card : ℝ) • Z a

/-- A level is an indexed family of all M^n selected squares. -/
abbrev Level (Q : Type*) (M : ℕ) := Σ n : ℕ, Fin (M ^ n) → Q

/-- W in the manuscript, including the zero contributions of empty squares. -/
noncomputable def average (a : Level Q M) : H :=
  ((↑(M ^ a.1) : ℝ)⁻¹) • ∑ i, Z (a.2 i)

def start (M : ℕ) (a : Q) : Level Q M := ⟨0, fun _ => a⟩

@[simp] theorem average_start (a : Q) : average Z (start M a) = Z a := by
  have hsum (n : ℕ) : (∑ _ : Fin n, Z a) = n • Z a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  change ((↑(M ^ 0) : ℝ)⁻¹) • (∑ _ : Fin (M ^ 0), Z a) = Z a
  rw [hsum, pow_zero, Nat.cast_one, inv_one, one_smul, one_smul]

def enumerate (M n : ℕ) : Fin (M ^ n) × Fin M ≃ Fin (M ^ (n+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ M n).symm)

def refineLevel (a : Level Q M) (f : Fin (M ^ a.1) → ℕ) : Level Q M :=
  ⟨a.1 + 1, fun k =>
    let ij := (enumerate M a.1).symm k
    g.child (a.2 ij.1) (f ij.1) ij.2⟩

/-- Exactly the relation of using an admissible translation in each parent. -/
def Follows (a b : Level Q M) : Prop :=
  ∃ f : Fin (M ^ a.1) → ℕ, (∀ i, f i ∈ g.cells (a.2 i)) ∧ b = g.refineLevel a f

/-- One parent's contribution to the new average. -/
noncomputable def contribution (n : ℕ) (a : Q) (k : ℕ) : H :=
  (↑(M ^ (n+1)) : ℝ)⁻¹ • ∑ j, Z (g.child a k j)

theorem average_refine (a : Level Q M) (f : Fin (M ^ a.1) → ℕ) :
    average Z (g.refineLevel a f) = ∑ i, g.contribution Z a.1 (a.2 i) (f i) := by
  let F := fun ij : Fin (M ^ a.1) × Fin M => Z (g.child (a.2 ij.1) (f ij.1) ij.2)
  change (↑(M ^ (a.1 + 1)) : ℝ)⁻¹ •
    (∑ k, F ((enumerate M a.1).symm k)) = _
  rw [(enumerate M a.1).symm.sum_comp F, Fintype.sum_prod_type, Finset.smul_sum]
  rfl

theorem sum_translated (hc : g.Consistent Z) (a : Q) (j : Fin M) :
    ∑ k ∈ g.cells a, Z (g.child a k j) = ((g.cells a).card : ℝ) • Z a := by
  rw [← hc a]
  exact Finset.sum_nbij (g.shift a j) (g.perm a j).mapsTo
    (g.perm a j).injOn (g.perm a j).surjOn (fun _ _ => rfl)

theorem mean_contribution (hc : g.Consistent Z) (hM : 0 < M) (n : ℕ) (a : Q) :
    ∑ k ∈ g.cells a, ((g.cells a).card : ℝ)⁻¹ • g.contribution Z n a k =
      (↑(M ^ n) : ℝ)⁻¹ • Z a := by
  have hp : 0 < ((g.cells a).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (g.nonempty a)
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  unfold contribution
  rw [← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_comm]
  simp_rw [g.sum_translated Z hc a]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_smul, Nat.cast_pow]
  rw [pow_succ]
  congr 1
  field_simp

theorem bound_contribution (hM : 0 < M) (n : ℕ) (a : Q) (k : ℕ) {D : ℝ}
    (hb : ∀ j, ‖Z (g.child a k j)‖ ≤ D) :
    ‖g.contribution Z n a k‖ ≤ D / (M : ℝ) ^ n := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hsum : ‖∑ j, Z (g.child a k j)‖ ≤ (M : ℝ) * D := by
    apply (norm_sum_le _ _).trans
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ
      (fun j => ‖Z (g.child a k j)‖) D (fun j _ => hb j)
  unfold contribution
  rw [norm_smul, Real.norm_eq_abs, Nat.cast_pow, abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ ((M : ℝ) ^ (n+1))⁻¹)).trans
  rw [pow_succ]
  exact le_of_eq (by field_simp)

variable (valid : ℕ → Q → Prop)

/-- Validity at a specific generation. -/
def Good (n : ℕ) (a : Level Q M) : Prop := a.1 = n ∧ ∀ i, valid n (a.2 i)

theorem cap_average {ξ : H} (hM : 0 < M)
    (hcap : ∀ n a, valid n a → ⟪ξ, Z a⟫_ℝ ≤ 1) {a : Level Q M} {n : ℕ}
    (ha : Good valid n a) : ⟪ξ, average Z a⟫_ℝ ≤ 1 := by
  have hp : 0 < (↑(M ^ a.1) : ℝ) := by positivity
  unfold average
  rw [real_inner_smul_right, inner_sum, inv_mul_le_iff₀ hp, mul_one]
  apply (sum_le_sum (fun i _ => hcap _ _ (ha.2 i))).trans
  simp

theorem refinable (hc : g.Consistent Z) (hM : 0 < M)
    (hchild : ∀ n a, valid n a → ∀ k ∈ g.cells a, valid (n+1) (g.tile a k))
    {a : Level Q M} {n : ℕ} (ha : Good valid n a) {D : ℝ}
    (hb : ∀ x, valid (n+1) x → ‖Z x‖ ≤ D) :
    Refinable (average Z) a (fun b => Good valid (n+1) b ∧ g.Follows a b)
      (M ^ n) (D / (M : ℝ) ^ n) := by
  obtain ⟨he, hva⟩ := ha
  subst n
  have hv (i : Fin (M ^ a.1)) (k : ℕ) (hk : k ∈ g.cells (a.2 i)) (j : Fin M) :
      valid (a.1 + 1) (g.child (a.2 i) k j) :=
    hchild _ _ (hva i) _ ((g.perm _ j).mapsTo hk)
  let o : Fin (M ^ a.1) → Options H (D / (M : ℝ) ^ a.1) := fun i => {
    indices := g.cells (a.2 i)
    p := fun _ => ((g.cells (a.2 i)).card : ℝ)⁻¹
    V := g.contribution Z a.1 (a.2 i)
    z := (↑(M ^ a.1) : ℝ)⁻¹ • Z (a.2 i)
    nonneg := fun _ _ => by positivity
    total := by
      have hcard : 0 < ((g.cells (a.2 i)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (g.nonempty (a.2 i))
      rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
    mean := g.mean_contribution Z hc hM a.1 (a.2 i)
    bound := fun k hk => g.bound_contribution Z hM _ _ _ (fun j => hb _ (hv i k hk j))
  }
  refine ⟨o, ?_, ?_⟩
  · exact Finset.smul_sum
  · intro f hf
    refine ⟨g.refineLevel a f, ⟨⟨rfl, ?_⟩, ⟨f, hf, rfl⟩⟩, g.average_refine Z a f⟩
    intro k
    exact hv _ _ (hf ((enumerate M a.1).symm k).1) ((enumerate M a.1).symm k).2

/-- The precise geometric square budget of (8.6). -/
theorem square_budget (hM : 0 < M) (H₀ L : ℝ) (n : ℕ) :
    (↑(M ^ n) : ℝ) * (H₀ * L ^ (n+1) / (M : ℝ) ^ n) ^ 2 =
      (H₀ * L * (L / Real.sqrt M) ^ n) ^ 2 := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have he : (Real.sqrt M ^ n) ^ 2 = (M : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hm.le]
  rw [Nat.cast_pow, div_pow L (Real.sqrt M), mul_pow (H₀ * L), div_pow (L ^ n) _ 2, he, pow_succ]
  field_simp
  ring

/-- Proposition 8.2 for a finite, dyadically refined translation grid.
In addition to the limiting vector this returns every selected family, the
transition between successive families and absolute summability of changes. -/
theorem proposition_8_2 [CompleteSpace H] (ξ : H) (a₀ : Q)
    {H₀ L : ℝ} (hH : 0 < H₀) (hL : 0 < L) (hLM : L ^ 2 < (M : ℝ))
    (hc : g.Consistent Z) (ha : valid 0 a₀) (hp : 0 < ⟪ξ, Z a₀⟫_ℝ)
    (hchild : ∀ n a, valid n a → ∀ k ∈ g.cells a, valid (n+1) (g.tile a k))
    (hb : ∀ n a, valid n a → ‖Z a‖ ≤ H₀ * L ^ n)
    (hcap : ∀ n a, valid n a → ⟪ξ, Z a⟫_ℝ ≤ 1) :
    ∃ (path : ℕ → Level Q M) (y : H), path 0 = start M a₀ ∧
      (∀ n, Good valid n (path n) ∧ g.Follows (path n) (path (n+1))) ∧
      Summable (fun n => ‖average Z (path (n+1)) - average Z (path n)‖) ∧
      Tendsto (fun n => average Z (path n)) atTop (𝓝 y) ∧
      ⟪ξ, Z a₀⟫_ℝ / 2 ≤ ⟪ξ, y⟫_ℝ ∧ y ≠ 0 := by
  have hm : 0 < (M : ℝ) := (sq_nonneg L).trans_lt hLM
  have hM : 0 < M := by exact_mod_cast hm
  have hs := Real.sqrt_pos_of_pos hm
  have hr : L / Real.sqrt M < 1 := by
    rw [div_lt_iff₀ hs, one_mul]
    nlinarith only [Real.sq_sqrt hm.le, hL, hs, hLM]
  have hstart : Good valid 0 (start M a₀) := ⟨rfl, fun _ => ha⟩
  have hp' : 0 < ⟪ξ, average Z (start M a₀)⟫_ℝ := by simpa using hp
  have hsel := selection (average Z) ξ (start M a₀) (Good valid) (fun _ => g.Follows)
    (fun n => M ^ n) (fun n => H₀ * L ^ (n+1) / (M : ℝ) ^ n)
    (mul_pos hH hL) (div_pos hL hs) hr (fun n => (square_budget hM H₀ L n).le)
    hstart hp' (fun _ _ h => cap_average Z valid hM hcap h)
    (fun n _ h => g.refinable Z valid hc hM hchild h (hb (n+1)))
  simpa only [average_start] using hsel

end Grid

/-- The parameters used in the manuscript satisfy the strict inequality
of the selection theorem. -/
theorem paper_parameters :
    0 < Real.sqrt 2048 ∧ Real.sqrt 2048 ^ 2 < (↑(128 ^ 2 : ℕ) : ℝ) := by
  constructor
  · positivity
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2048)]
    norm_num


noncomputable section ComplexCase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local instance realHilbert : InnerProductSpace ℝ E :=
  InnerProductSpace.rclikeToReal ℂ E

/-- Complex form of Proposition 8.2. The imaginary part vanishes at the
limit whenever it vanishes for the square averages. -/
theorem Grid.complex_selection (g : Grid Q M) (Z : Q → E) (valid : ℕ → Q → Prop)
    (ξ : E) (a₀ : Q) {H₀ L : ℝ}
    (hH : 0 < H₀) (hL : 0 < L) (hLM : L ^ 2 < (M : ℝ))
    (hc : g.Consistent Z) (ha : valid 0 a₀) (hp : 0 < (⟪ξ, Z a₀⟫_ℂ).re)
    (hchild : ∀ n a, valid n a → ∀ k ∈ g.cells a, valid (n+1) (g.tile a k))
    (hb : ∀ n a, valid n a → ‖Z a‖ ≤ H₀ * L ^ n)
    (hcap : ∀ n a, valid n a → (⟪ξ, Z a⟫_ℂ).re ≤ 1)
    (him : ∀ n a, valid n a → (⟪ξ, Z a⟫_ℂ).im = 0) :
    ∃ (path : ℕ → Grid.Level Q M) (y : E), path 0 = Grid.start M a₀ ∧
      (∀ n, Grid.Good valid n (path n) ∧ g.Follows (path n) (path (n+1))) ∧
      Summable (fun n => ‖Grid.average Z (path (n+1)) - Grid.average Z (path n)‖) ∧
      Tendsto (fun n => Grid.average Z (path n)) atTop (𝓝 y) ∧
      (⟪ξ, Z a₀⟫_ℂ).re / 2 ≤ (⟪ξ, y⟫_ℂ).re ∧ (⟪ξ, y⟫_ℂ).im = 0 ∧ y ≠ 0 := by
  obtain ⟨p, y, h0, hg, hs, ht, hpair, hy⟩ :=
    g.proposition_8_2 Z valid ξ a₀ hH hL hLM hc ha hp hchild hb hcap
  refine ⟨p, y, h0, hg, hs, ht, hpair, ?_, hy⟩
  have hzero (n : ℕ) : (⟪ξ, Grid.average Z (p n)⟫_ℂ).im = 0 := by
    unfold Grid.average
    rw [← algebraMap_smul ℂ ((↑(M ^ (p n).1) : ℝ)⁻¹), RCLike.algebraMap_eq_ofReal,
      inner_smul_real_right, inner_sum, Complex.smul_im, Complex.im_sum]
    rw [Finset.sum_eq_zero (fun i _ => him _ _ ((hg n).1.2 i)), smul_zero]
  have hlim : Tendsto (fun n => ⟪ξ, Grid.average Z (p n)⟫_ℂ) atTop (𝓝 ⟪ξ, y⟫_ℂ) :=
    tendsto_const_nhds.inner ht
  have hz := (Complex.continuous_im.tendsto _).comp hlim
  simp only [Function.comp_def, hzero] at hz
  exact tendsto_nhds_unique hz tendsto_const_nhds

end ComplexCase


/-! ## Uniform stopping and the two bounds in Lemma 8.1

An integer index k denotes the length 2^(-k). The outer radius has index
n+70 when the parent side has index n. The side of an inspected piece is
70 steps below its test radius. The test radius for piece m is indexed by
n+70+m. Stopping and slow decrease use different centres.
-/

noncomputable section
namespace Stopping

def rad (k : ℕ) : ℝ := (1/2 : ℝ) ^ k

theorem rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity

theorem rad_anti : Antitone rad := by
  intro m n h
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h

theorem rad_step (k : ℕ) : rad (k+1) = rad k / 2 := by
  unfold rad
  rw [pow_succ]
  ring

theorem rad_mul (m n : ℕ) : rad (m+n) = rad m * rad n := pow_add _ _ _

theorem scale : rad 70 = ((↑(128 ^ 2 : ℕ) : ℝ) ^ 5)⁻¹ := by
  norm_num [rad]

/-- Membership with closed endpoints also controls the closures of the
half-open pieces. -/
def InSquare (a corner : ℂ) (side : ℝ) : Prop :=
  (corner.re ≤ a.re ∧ a.re ≤ corner.re + side) ∧
  (corner.im ≤ a.im ∧ a.im ≤ corner.im + side)

theorem same_square {a z corner : ℂ} {side : ℝ}
    (ha : InSquare a corner side) (hz : InSquare z corner side) :
    dist a z ≤ 2 * side := by
  obtain ⟨⟨ha1, ha2⟩, ha3, ha4⟩ := ha
  obtain ⟨⟨hz1, hz2⟩, hz3, hz4⟩ := hz
  rw [Complex.dist_eq]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, two_mul]
  exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Compactness gives one depth bound for all branches, even when the
representatives chosen in the inspected squares vary between levels. -/
theorem uniform_stop (E : Set ℂ) (b : ℕ → ℂ → ℝ) (R : ℕ)
    (hE : IsCompact E) (hc : ∀ i, ContinuousOn (b i) E)
    (hanti : ∀ x ∈ E, Antitone (fun k => b k x))
    (hzero : ∀ x ∈ E, Tendsto (fun k => b k x) atTop (𝓝 0))
    (hlower : ∀ x ∈ E, rad R ^ 2 ≤ b R x) :
    ∃ J : ℕ, ∀ k ≥ J, ∀ x ∈ E, b k x ≤ b R x / 128 := by
  have hu : TendstoUniformlyOn b (fun _ => 0) atTop E :=
    Antitone.tendstoUniformlyOn_of_forall_tendsto hE hc hanti continuousOn_const hzero
  have hp : 0 < rad R ^ 2 / 128 := by have := rad_pos R; positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hu _ hp)
  refine ⟨J, fun k hk x hx => ?_⟩
  have hh := hJ k hk x hx
  rw [Real.dist_eq, zero_sub, abs_neg] at hh
  linarith only [le_abs_self (b k x), hh, hlower x hx]

theorem first_stop {E : Set ℂ} {b : ℕ → ℂ → ℝ} {R J : ℕ}
    (hu : ∀ k ≥ J, ∀ x ∈ E, b k x ≤ b R x / 128)
    (hpos : ∀ x ∈ E, 0 < b R x)
    (c : ℕ → ℂ) (hc : ∀ k, c k ∈ E) :
    ∃ m : ℕ, m+1 ≤ J ∧ b (R+m+1) (c (m+1)) ≤ b R (c (m+1)) / 128 ∧
      (∀ i ≤ m, b R (c i) / 128 < b (R+i) (c i)) := by
  classical
  let P := fun i => b (R+i) (c i) ≤ b R (c i) / 128
  have hJ : P J := hu _ (Nat.le_add_left _ _) _ (hc J)
  have hex : ∃ i, P i := ⟨J, hJ⟩
  have hfirst := Nat.find_spec hex
  have hbound := Nat.find_min' hex hJ
  have hprev := fun i (hi : i < Nat.find hex) => Nat.find_min hex hi
  cases h : Nat.find hex with
  | zero =>
    rw [h] at hfirst
    change b R (c 0) ≤ b R (c 0) / 128 at hfirst
    linarith only [hfirst, hpos _ (hc 0)]
  | succ m =>
    rw [h] at hfirst hbound hprev
    exact ⟨m, hbound, hfirst, fun i hi => not_le.mp (hprev i (Nat.lt_succ_of_le hi))⟩

/-- Cost of 70 steps before testing, one final halving and 70 steps after
testing, all at the same evaluation point. -/
theorem dyadic_cost : (1:ℝ)/4 ≤ Real.exp (-(1:ℝ)/1000) ^ 141 := by
  rw [← Real.exp_natCast_mul]
  apply le_trans _ (Real.add_one_le_exp _)
  norm_num

theorem iterate_slow {b : ℕ → ℝ} {n : ℕ}
    (h : ∀ k ≥ n, Real.exp (-(1:ℝ)/1000) * b k ≤ b (k+1))
    {k : ℕ} (hk : n ≤ k) (i : ℕ) :
    Real.exp (-(1:ℝ)/1000) ^ i * b k ≤ b (k+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans
      (h _ (hk.trans (Nat.le_add_right _ _)))

theorem centre_factor {a z : ℂ} {k j : ℕ}
    (hclose : dist a z ≤ 2 * rad (j+70)) (hkj : k ≤ j) :
    (1 + dist a z / rad k) ^ 2 ≤ 2 := by
  have hd : dist a z / rad k ≤ 1/4 := by
    apply (div_le_iff₀ (rad_pos k)).mpr
    rw [rad_mul] at hclose
    have h70 : rad 70 ≤ 1/8 := by norm_num [rad]
    have h := mul_le_mul_of_nonneg_left h70 (rad_pos j).le
    linarith only [h, hclose, rad_anti hkj]
  have hd0 : 0 ≤ dist a z / rad k := div_nonneg dist_nonneg (rad_pos k).le
  nlinarith only [hd, hd0]

/-- A failed test one step earlier, together with the two changes of centre
and the slow decreases, gives the lower bound at every point of the piece. -/
theorem retained_mass (b : ℕ → ℂ → ℝ) (n m : ℕ) (a z : ℂ)
    (hpos : ∀ k ≥ n, 0 ≤ b k a ∧ 0 ≤ b k z)
    (hslow : ∀ k ≥ n, Real.exp (-(1:ℝ)/1000) * b k a ≤ b (k+1) a)
    (hmove : ∀ k ≥ n,
      b k z ≤ (1 + dist z a / rad k) ^ 2 * b k a ∧
      b k a ≤ (1 + dist a z / rad k) ^ 2 * b k z)
    (hnear : dist a z ≤ 2 * rad (n+70+m+70))
    (hfailed : b (n+70) z / 128 < b (n+70+m) z) :
    b n a / 2048 ≤ b (n+70+m+1+70) a := by
  have hn : n ≤ n+70 := Nat.le_add_right _ _
  have hn' := hn.trans (Nat.le_add_right (n+70) m)
  have hnear' : dist z a ≤ 2 * rad (n+70+m+70) := by rwa [dist_comm]
  have hleft := (hmove _ hn').1.trans
    (mul_le_mul_of_nonneg_right (centre_factor hnear' le_rfl) (hpos _ hn').1)
  have hright := (hmove _ hn).2.trans
    (mul_le_mul_of_nonneg_right (centre_factor hnear (Nat.le_add_right _ _)) (hpos _ hn).2)
  have hmid : b (n+70) a / 512 ≤ b (n+70+m) a := by
    linarith only [hleft, hright, hfailed]
  let d := Real.exp (-(1:ℝ)/1000)
  have hd : 0 < d := Real.exp_pos _
  have h1 : d ^ 70 * b n a ≤ b (n+70) a := iterate_slow hslow le_rfl 70
  have h2 := hslow _ hn'
  have h3 : d ^ 70 * b (n+70+m+1) a ≤ b (n+70+m+1+70) a :=
    iterate_slow hslow (hn'.trans (Nat.le_succ _)) 70
  have h4 : d ^ 70 * b n a / 512 ≤ b (n+70+m) a :=
    (div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 512)).trans hmid
  have h5 := (mul_le_mul_of_nonneg_left h4 hd.le).trans h2
  apply le_trans _ ((mul_le_mul_of_nonneg_left h5 (pow_pos hd 70).le).trans h3)
  have hcost : (1:ℝ)/4 * b n a ≤ d ^ 141 * b n a :=
    mul_le_mul_of_nonneg_right dyadic_cost (hpos _ le_rfl).1
  linarith only [hcost]

open Hyponormal.Correction
open ContinuousLinearMap
open scoped InnerProduct

variable {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def point (T : X →L[ℂ] X) (a : ℂ) : X →L[ℂ] X := a • ContinuousLinearMap.id ℂ X - T

variable (T : X →L[ℂ] X) (ξ : X)

/-- The actual regularized scalar entry at the indicated dyadic radius. -/
def weight (k : ℕ) (a : ℂ) : ℝ :=
  rad k ^ 2 + err (point T a) (rad_pos k) ξ ^ 2

theorem weight_pos (k : ℕ) (a : ℂ) : 0 < weight T ξ k a :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (rad_pos k)) (sq_nonneg _)

omit [CompleteSpace X] in
theorem shift_point (a z : ℂ) : shift (point T a) (z - a) = point T z := by
  unfold point shift
  rw [sub_smul]
  abel

theorem weight_move (k : ℕ) (a z : ℂ) :
    weight T ξ k z ≤ (1 + dist z a / rad k)^2 * weight T ξ k a := by
  have h := move_b (point T a) (z-a) (rad_pos k) ξ
  rw [shift_point] at h
  rw [Complex.dist_eq]
  exact h

theorem weight_continuous (k : ℕ) : Continuous (weight T ξ k) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hr := rad_pos k
  have hu : Tendsto (fun z => (1 + dist z a / rad k)^2 * weight T ξ k a)
      (𝓝 a) (𝓝 (weight T ξ k a)) := by
    have h : Continuous (fun z => (1 + dist z a / rad k)^2 * weight T ξ k a) := by
      fun_prop
    simpa using h.tendsto a
  have hl : Tendsto (fun z => weight T ξ k a / (1 + dist a z / rad k)^2)
      (𝓝 a) (𝓝 (weight T ξ k a)) := by
    have h : Continuous (fun z => weight T ξ k a / (1 + dist a z / rad k)^2) := by
      have hn (z : ℂ) : (1 + dist a z / rad k)^2 ≠ 0 := by positivity
      exact Continuous.div continuous_const (by fun_prop) hn
    simpa using h.tendsto a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu ?_ (weight_move T ξ k a)
  intro z
  apply (div_le_iff₀ (by positivity : 0 < (1 + dist a z / rad k)^2)).mpr
  rw [mul_comm]
  exact weight_move T ξ k z a

theorem weight_antitone (a : ℂ) : Antitone (fun k => weight T ξ k a) := by
  intro i j hij
  have h := rad_anti hij
  let A := point T a
  let u := minimizer A (rad_pos i) ξ
  have he : err A (rad_pos i) ξ ^ 2 = ‖ξ - A u‖ ^ 2 + (rad i * ‖u‖) ^ 2 := by
    rw [err_sq, residual_apply]
  have h1 := minimum A (rad_pos j) ξ u
  have h2 := pow_le_pow_left₀ (rad_pos j).le h 2
  have h3 := pow_le_pow_left₀ (mul_nonneg (rad_pos j).le (norm_nonneg u))
    (mul_le_mul_of_nonneg_right h (norm_nonneg u)) 2
  change rad j ^ 2 + err A (rad_pos j) ξ ^ 2 ≤ rad i ^ 2 + err A (rad_pos i) ξ ^ 2
  linarith only [he, h1, h2, h3]

theorem weight_zero (a : ℂ) (hd : DenseRange (point T a)) :
    Tendsto (fun k => weight T ξ k a) atTop (𝓝 0) := by
  have hr : Tendsto rad atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have herr : Tendsto (fun k => err (point T a) (rad_pos k) ξ) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall
      (fun k => h.trans_le (err_nonneg _ _ _)), ?_⟩
    intro ε hε
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp hd ξ ε hε
    rw [dist_eq_norm] at hu
    have ht : Tendsto (fun k => ‖ξ - point T a u‖ + rad k * ‖u‖) atTop
        (𝓝 ‖ξ - point T a u‖) := by
      simpa using (hr.mul_const ‖u‖).const_add ‖ξ - point T a u‖
    exact (ht.eventually_lt_const hu).mono (fun k hk =>
      (trial (point T a) (rad_pos k) ξ u).trans_lt hk)
  simpa only [weight, zero_pow (by decide : 2 ≠ 0), zero_add] using
    (hr.pow 2).add (herr.pow 2)

attribute [local instance] InnerProductSpace.complexToReal

/-- Input from Proposition 6.1. Both operators in this comparison are
the actual two-radius defect operators from Section 7. -/
def Comparison (D : F →L[ℂ] X) (E : Set ℂ) (n : ℕ) : Prop :=
  ∀ i ≥ n, ∀ j ≥ i, ∀ a ∈ E, ∀ u : F,
    ⟪defectOp (point T a) D (rad_pos j) u, u⟫_ℝ ≤
      32 * (weight T ξ j a / weight T ξ i a) *
        ⟪defectOp (point T a) D (rad_pos i) u, u⟫_ℝ

theorem half_at_stop {D : F →L[ℂ] X} {E : Set ℂ} {n i j : ℕ} {a : ℂ}
    (hcomp : Comparison T ξ D E n) (hi : n ≤ i) (hj : i ≤ j) (ha : a ∈ E)
    (ht : weight T ξ j a ≤ weight T ξ i a / 128) :
    Half (point T a) D (rad_pos j) (rad_pos i) := by
  have hr : weight T ξ j a / weight T ξ i a ≤ 1/128 := by
    apply (div_le_iff₀ (weight_pos T ξ i a)).mpr
    linarith only [ht]
  intro u
  have hnon : 0 ≤ ⟪defectOp (point T a) D (rad_pos i) u, u⟫_ℝ := by
    rw [defect_form]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [hcomp i hi j hj a ha u, mul_le_mul_of_nonneg_right hr hnon, hnon]

/-- All guarantees of the stopping rule on a branch meeting E. Its centre
at stage i need only belong to E. A test-point in the final piece belongs
to the immediate predecessor square, as used by the last field. -/
structure Stopped (D : F →L[ℂ] X) (E : Set ℂ) (n m : ℕ) (c : ℕ → ℂ) : Prop where
  radius_lt : rad (n+70+m+1) < rad (n+70)
  small : rad (n+70+m+1+70) ≤ (rad 70 * rad 70) * rad n
  first : ∀ i ≤ m, weight T ξ (n+70) (c i) / 128 < weight T ξ (n+70+i) (c i)
  test : weight T ξ (n+70+m+1) (c (m+1)) ≤ weight T ξ (n+70) (c (m+1)) / 128
  half : Half (point T (c (m+1))) D (rad_pos (n+70+m+1)) (rad_pos (n+70))
  retained : ∀ (a z : ℂ), a ∈ E → InSquare a z (rad (n+70+m+70)) →
      InSquare (c m) z (rad (n+70+m+70)) →
      weight T ξ n a / 2048 ≤ weight T ξ (n+70+m+1+70) a

/-- Lemma 8.1 with one bound J on the subdivision depth for all branches.
The hypotheses on the scalar field are deduced directly from the
minimization problem except for the input from Corollary 5.2. -/
theorem lemma_8_1 (D : F →L[ℂ] X) (E : Set ℂ) (n : ℕ)
    (hE : IsCompact E) (hd : ∀ a ∈ E, DenseRange (point T a))
    (hslow : ∀ a ∈ E, ∀ k ≥ n,
      Real.exp (-(1:ℝ)/1000) * weight T ξ k a ≤ weight T ξ (k+1) a)
    (hcomp : Comparison T ξ D E n) :
    ∃ J : ℕ, ∀ c : ℕ → ℂ, (∀ i, c i ∈ E) →
      ∃ m, m+1 ≤ J ∧ Stopped T ξ D E n m c := by
  obtain ⟨J, hJ⟩ := uniform_stop E (weight T ξ) (n+70) hE
    (fun i => (weight_continuous T ξ i).continuousOn)
    (fun a _ => weight_antitone T ξ a) (fun a ha => weight_zero T ξ a (hd a ha))
    (fun a _ => le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨J, fun c hc => ?_⟩
  obtain ⟨m, hm, ht, hprev⟩ := first_stop hJ (fun a _ => weight_pos T ξ _ a) c hc
  have hidx : n+70 ≤ n+70+m+1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have hr : rad (n+70+m+1) < rad (n+70) := by
    rw [rad_step]
    linarith only [rad_anti (Nat.le_add_right (n+70) m), rad_pos (n+70)]
  refine ⟨m, hm, hr, ?_, hprev, ht,
    half_at_stop T ξ hcomp (Nat.le_add_right _ _) hidx (hc _) ht, ?_⟩
  · rw [rad_mul (n+70+m+1) 70]
    have hx := mul_le_mul_of_nonneg_right hr.le (rad_pos 70).le
    rw [rad_mul n 70] at hx
    linarith only [hx]
  · intro a z ha haz hcz
    exact retained_mass (weight T ξ) n m a (c m)
      (fun k _ => ⟨(weight_pos T ξ k a).le, (weight_pos T ξ k (c m)).le⟩)
      (hslow a ha) (fun k _ => ⟨weight_move T ξ k a (c m), weight_move T ξ k (c m) a⟩)
      (same_square haz hcz) (hprev m le_rfl)

/-- Feed the stopping certificate directly to the correction theorem.
The very same correction works at every distant test point. -/
theorem Stopped.correct {D : F →L[ℂ] X} {E : Set ℂ} {n m : ℕ} {c : ℕ → ℂ}
    (h : Stopped T ξ D E n m c)
    (hcomm : (T†).comp T = T.comp (T†) + D.comp (D†)) (x : X) :
    let a := c (m+1)
    let r := rad (n+70+m+1)
    let R := rad (n+70)
    let d := err (point T a) (rad_pos (n+70+m+1)) x
    ∃ g u : X, ‖g‖ ≤ 5 * d ∧ ‖(D†) g‖ ≤ 2 * R * d ∧ ‖point T a g‖ ≤ 7 * R * d ∧
      x - g = point T a u ∧ ‖u‖ ≤ 5 * d / r ∧
      ∀ z : ℂ, z ≠ a → ∀ (t : ℝ) (ht : 0 < t),
        err (point T z) ht g ≤ 7 * (R + t) / dist z a * d := by
  let a := c (m+1)
  have htr : ((point T a)†).comp (point T a) =
      (point T a).comp ((point T a)†) + D.comp (D†) := by
    ext v
    have hv : (T†) (T v) = T ((T†) v) + D ((D†) v) :=
      congrArg (fun A : X →L[ℂ] X => A v) hcomm
    simp only [point, map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, hv]
    simp only [RingHom.id_apply, smul_sub]
    rw [smul_comm]
    abel
  obtain ⟨g, u, h1, h2, h3, h4, h5, hfar⟩ :=
    correction_with_far _ D htr _ _ h.radius_lt h.half x
  refine ⟨g, u, h1, h2, h3, h4, h5, fun z hz t ht => ?_⟩
  have htest := hfar (z-a) (sub_ne_zero.mpr hz) t ht
  rw [shift_point] at htest
  rw [Complex.dist_eq]
  exact htest

end Stopping

/-! ## Concrete finite grids and separation

In a parent of side s let the finest common mesh have 128 t cells in
each coordinate. Translation is addition in the product of cyclic groups.
Every shift permutes the cells, even when the grid crosses the boundary.
The estimates use ordinary planar distances, not the torus metric.
-/
namespace Mesh
open Stopping

abbrev Cell (t : ℕ) := Fin (128*t) × Fin (128*t)
abbrev Index := Fin 128 × Fin 128

variable {t : ℕ}

def offset (ht : 0 < t) (i : Fin 128) : Fin (128*t) :=
  ⟨i.val * t, Nat.mul_lt_mul_of_pos_right i.isLt ht⟩

def shifted (ht : 0 < t) (u : Cell t) (i : Index) : Cell t :=
  (u.1 + offset ht i.1, u.2 + offset ht i.2)

lemma wrap {N : ℕ} (u v : Fin N) :
    (u + v).val = u.val + v.val ∨ (u + v).val + N = u.val + v.val := by
  rw [Fin.val_add]
  by_cases h : u.val + v.val < N
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]
    omega

lemma index_gap (ht : 0 < t) (u : Fin (128*t)) {i j : Fin 128} (hne : i ≠ j) :
    (u + offset ht i).val + t ≤ (u + offset ht j).val ∨
      (u + offset ht j).val + t ≤ (u + offset ht i).val := by
  have hi := Nat.mul_le_mul_right t (show i.val + 1 ≤ 128 from i.isLt)
  have hj := Nat.mul_le_mul_right t (show j.val + 1 ≤ 128 from j.isLt)
  have hd : i.val * t + t ≤ j.val * t ∨ j.val * t + t ≤ i.val * t := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with h | h
    · left
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right t (Nat.succ_le_of_lt h)
    · right
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right t (Nat.succ_le_of_lt h)
  have hx := wrap u (offset ht i)
  have hy := wrap u (offset ht j)
  simp only [offset, Nat.add_mul, one_mul] at hx hy hi hj ⊢
  omega

def axis (a s : ℝ) (i : Fin (128*t)) := a + s * i.val / (128 * (t:ℝ))

lemma axis_gap_one (ht : 0 < t) (a : ℝ) {s : ℝ} (hs : 0 < s)
    {x y : Fin (128*t)} (hxy : x.val + t ≤ y.val) :
    s/128 ≤ axis a s y - axis a s x := by
  have h : (x.val:ℝ) + (t:ℝ) ≤ (y.val:ℝ) := by exact_mod_cast hxy
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  unfold axis
  rw [add_sub_add_left_eq_sub, ← sub_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

lemma axis_gap (ht : 0 < t) (a : ℝ) {s : ℝ} (hs : 0 < s)
    (u : Fin (128*t)) {i j : Fin 128} (hne : i ≠ j) :
    s/128 ≤ |axis a s (u + offset ht i) - axis a s (u + offset ht j)| := by
  rcases index_gap ht u hne with h | h
  · rw [abs_sub_comm]
    exact (axis_gap_one ht a hs h).trans (le_abs_self _)
  · exact (axis_gap_one ht a hs h).trans (le_abs_self _)

def sample (a : ℂ) (s : ℝ) (u : Cell t) : ℂ := ⟨axis a.re s u.1, axis a.im s u.2⟩

theorem grid_separation (ht : 0 < t) (a : ℂ) {s : ℝ} (hs : 0 < s)
    (u : Cell t) {i j : Index} (hne : i ≠ j) :
    s / 128 ≤ dist (sample a s (shifted ht u i)) (sample a s (shifted ht u j)) := by
  rw [Complex.dist_eq]
  by_cases h : i.1 = j.1
  · have h' : i.2 ≠ j.2 := fun he => hne (Prod.ext h he)
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im]
    exact axis_gap ht a.im hs u.2 h'
  · apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re]
    exact axis_gap ht a.re hs u.1 h

/-- Distinct translated points give distinct stopped pieces, even with
their boundaries included. -/
theorem piece_separation (ht : 0 < t) (a : ℂ) {s : ℝ} (hs : 0 < s)
    (u : Cell t) {i j : Index} (hne : i ≠ j)
    {p q x y : ℂ} {l r : ℝ} (hl : l ≤ rad 70 * rad 70 * s) (hr : r ≤ rad 70 * rad 70 * s)
    (hi : InSquare (sample a s (shifted ht u i)) p l)
    (hj : InSquare (sample a s (shifted ht u j)) q r)
    (hx : InSquare x p l) (hy : InSquare y q r) :
    s / 256 ≤ dist x y := by
  have hcost : rad 70 * rad 70 ≤ 1/1024 := by norm_num [rad]
  have htri := dist_triangle4 (sample a s (shifted ht u i)) x y
    (sample a s (shifted ht u j))
  linarith only [grid_separation ht a hs u hne, htri, same_square hi hx,
    same_square hy hj, hl, hr, mul_le_mul_of_nonneg_right hcost hs.le]


/-- Translate on the finite torus and encode a pair of indices by one
integer. This is a permutation for each fixed grid point. -/
def permutation (ht : 0 < t) (i : Index) : Equiv.Perm (Fin ((128*t)*(128*t))) :=
  letI : NeZero (128*t) := ⟨(Nat.mul_pos (by decide) ht).ne'⟩
  finProdFinEquiv.symm.trans
    ((Equiv.addRight ((offset ht i.1, offset ht i.2) : Cell t)).trans finProdFinEquiv)

def extend {N : ℕ} (e : Equiv.Perm (Fin N)) (k : ℕ) : ℕ :=
  if h : k < N then (e ⟨k,h⟩).val else 0

theorem extend_bijOn {N : ℕ} (e : Equiv.Perm (Fin N)) :
    Set.BijOn (extend e) (Finset.range N : Set ℕ) (Finset.range N : Set ℕ) := by
  rw [Finset.coe_range]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    change k < N at hk
    change extend e k < N
    rw [extend, dite_eq_left hk]
    exact Fin.isLt _
  · intro k hk l hl he
    change k < N at hk
    change l < N at hl
    rw [extend, dite_eq_left hk, extend, dite_eq_left hl] at he
    exact congrArg Fin.val (e.injective (Fin.ext he))
  · intro k hk
    change k < N at hk
    let x := e.symm ⟨k,hk⟩
    refine ⟨x.val, x.isLt, ?_⟩
    rw [extend, dite_eq_left x.isLt]
    change (e (e.symm ⟨k,hk⟩)).val = k
    rw [e.apply_symm_apply]

/-- Input to the selection theorem from a common mesh in each parent.
The label of a cell is the stopped piece that contains that cell. -/
def grid (size : Q → ℕ) (pos : ∀ a, 0 < size a)
    (label : ∀ a, Cell (size a) → Q) : Grid Q (128*128) where
  cells a := Finset.range ((128*size a)*(128*size a))
  nonempty a := Finset.nonempty_range_iff.mpr (by have := pos a; positivity)
  tile a k := if h : k < (128*size a)*(128*size a)
    then label a (finProdFinEquiv.symm ⟨k,h⟩) else a
  shift a j := extend (permutation (pos a) (finProdFinEquiv.symm j))
  perm a j := extend_bijOn _

theorem grid_child (size : Q → ℕ) (pos : ∀ a, 0 < size a)
    (label : ∀ a, Cell (size a) → Q) (a : Q)
    (k : Fin ((128*size a)*(128*size a))) (j : Fin (128*128)) :
    (grid size pos label).child a k.val j =
      label a (shifted (pos a) (finProdFinEquiv.symm k) (finProdFinEquiv.symm j)) := by
  let e := permutation (pos a) (finProdFinEquiv.symm j)
  change (if h : extend e k.val < (128*size a)*(128*size a)
    then label a (finProdFinEquiv.symm ⟨extend e k.val,h⟩) else a) = _
  have hk : extend e k.val = (e k).val := by rw [extend, dite_eq_left k.isLt]
  simp only [hk, dite_eq_left (e k).isLt, Fin.eta]
  change label a (finProdFinEquiv.symm (finProdFinEquiv
    (shifted (pos a) (finProdFinEquiv.symm k) (finProdFinEquiv.symm j)))) = _
  rw [Equiv.symm_apply_apply]

/-- A usual weighted sum over the partition pieces is precisely the
consistency needed by the selection theorem. Each fibre counts the cells
of that piece, so its count divided by the total gives the area ratio. -/
theorem grid_consistency {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [DecidableEq Q] (size : Q → ℕ) (pos : ∀ a, 0 < size a)
    (label : ∀ a, Cell (size a) → Q) (pieces : Q → Finset Q) (Z : Q → Y)
    (hlabel : ∀ a u, label a u ∈ pieces a)
    (hadd : ∀ a, Z a = ∑ b ∈ pieces a,
      (((Finset.univ.filter fun u => label a u = b).card : ℝ) /
        (Fintype.card (Cell (size a)) : ℝ)) • Z b) :
    (grid size pos label).Consistent Z := by
  intro a
  have hp : (Fintype.card (Cell (size a)) : ℝ) ≠ 0 := by
    have hs := pos a
    rw [Fintype.card_prod, Fintype.card_fin]
    positivity
  have hn : ((grid size pos label).cells a).card = Fintype.card (Cell (size a)) := by
    simp [grid, Cell]
  rw [hn]
  calc
    _ = ∑ u : Cell (size a), Z (label a u) := by
      change (∑ k ∈ Finset.range ((128*size a)*(128*size a)),
        Z ((grid size pos label).tile a k)) = _
      rw [Finset.sum_range]
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ ?_
      intro k
      simp [grid, k.isLt]
    _ = ∑ b ∈ pieces a, ∑ _ ∈ Finset.univ.filter (fun u => label a u = b), Z b :=
      (Finset.sum_fiberwise_of_maps_to' (g := label a) (fun u _ => hlabel a u) Z).symm
    _ = _ := by
      rw [hadd a, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_div_cancel₀ _ hp]

theorem grid_pieces_separated (size : Q → ℕ) (pos : ∀ a, 0 < size a)
    (label : ∀ a, Cell (size a) → Q) (corner : Q → ℂ) (side : Q → ℝ)
    (a : Q) (ha : 0 < side a)
    (hsmall : ∀ u, side (label a u) ≤ Stopping.rad 70 * Stopping.rad 70 * side a)
    (hcontained : ∀ u, Stopping.InSquare (sample (corner a) (side a) u)
      (corner (label a u)) (side (label a u)))
    (k : Fin ((128*size a)*(128*size a))) (i j : Fin (128*128)) (hij : i ≠ j)
    (x y : ℂ)
    (hx : Stopping.InSquare x (corner ((grid size pos label).child a k.val i))
      (side ((grid size pos label).child a k.val i)))
    (hy : Stopping.InSquare y (corner ((grid size pos label).child a k.val j))
      (side ((grid size pos label).child a k.val j))) :
    side a / 256 ≤ dist x y := by
  rw [grid_child] at hx hy
  exact piece_separation (pos a) (corner a) ha (finProdFinEquiv.symm k)
    (fun h => hij (finProdFinEquiv.symm.injective h)) (hsmall _) (hsmall _)
    (hcontained _) (hcontained _) hx hy

end Mesh
end

namespace Stopping
variable {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Along an active ancestral chain, the lower bound for the scalar entry
depends only on the generation, not on the depths of the subdivisions. -/
theorem level_weight {T : X →L[ℂ] X} {ξ : X} {D : F →L[ℂ] X} {E : Set ℂ}
    (n : ℕ) (idx m : ℕ → ℕ) (c : ℕ → ℕ → ℂ) (corner : ℕ → ℂ)
    (a : ℂ) (ha : a ∈ E)
    (hs : ∀ k < n, Stopped T ξ D E (idx k) (m k) (c k))
    (hi : ∀ k < n, idx (k+1) = idx k + 70 + m k + 1 + 70)
    (ht : ∀ k < n, InSquare a (corner k) (rad (idx k + 70 + m k + 70)))
    (hc : ∀ k < n, InSquare (c k (m k)) (corner k) (rad (idx k + 70 + m k + 70))) :
    (rad (idx 0)) ^ 2 / 2048 ^ n ≤ weight T ξ (idx n) a := by
  have h (j : ℕ) (hj : j ≤ n) : rad (idx 0) ^ 2 / 2048 ^ j ≤ weight T ξ (idx j) a := by
    induction j with
    | zero =>
      rw [pow_zero, div_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    | succ j ih =>
      have hj' : j < n := hj
      rw [hi j hj', pow_succ (2048:ℝ) j, ← div_div]
      exact (div_le_div_of_nonneg_right (ih (Nat.le_of_lt hj')) (by norm_num : (0:ℝ) ≤ 2048)).trans
        ((hs j hj').retained a (corner j) ha (ht j hj') (hc j hj'))
  exact h n le_rfl

/-- The corresponding substitution in the norm bounds of Lemma 7.2. -/
theorem level_factor (b : ℝ) (k n : ℕ) :
    b / Real.sqrt (rad k ^ 2 / 2048 ^ n) =
      b / rad k * Real.sqrt 2048 ^ n := by
  have hh : (Real.sqrt 2048 ^ n) ^ 2 = (2048 : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  have hs : Real.sqrt ((2048:ℝ)^n) = Real.sqrt 2048 ^ n := by
    rw [← hh, Real.sqrt_sq (by positivity)]
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (rad_pos _).le, hs]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]

end Stopping

end Hyponormal.Selection
