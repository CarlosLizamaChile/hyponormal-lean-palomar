module

public import Hyponormal.Selection
public import Hyponormal.Pairing
public import Hyponormal.Correction
public import Hyponormal.Orbits

@[expose] public section


/-! # From stopped squares to a hyperinvariant subspace

This file connects the actual least-squares corrections of §7 to the
geometric estimates of §9. The input consists of separated levels of stopped
squares with the order inequality of §8 and the selected adjoint averages.
No correction sequence, residual decay, or limit for the first vector is
postulated. The geometric majorant ρ^n ‖ξ‖ replaces the maxima d_(n+1).
-/

noncomputable section
namespace Hyponormal.Bridge

open Filter Pairing
open scoped Topology InnerProductSpace InnerProduct

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {T : H →L[ℂ] H} {D : F →L[ℂ] H} {M : ℕ}

abbrev Index (M n : ℕ) := Fin (M^n)

/-- Geometry of selected levels. 'active' denotes squares meeting E. The
    last common ancestor is k+1 generations back. The cardinality hypothesis
    is the bound by the total number of descendants of this ancestor. -/
structure Geometry (M : ℕ) where
  q : ℝ
  β : ℝ
  δ : ℝ
  l : ℝ
  rootSide : ℝ
  hM : 0 < M
  hq : 0 < q
  hβ : 0 ≤ β
  hδ : 0 ≤ δ
  hl : 0 ≤ l
  hMl : (M : ℝ) * l < 1
  hℓ : 0 < rootSide
  hρ : 0 ≤ rate q M β δ l
  hMρ : (M : ℝ) * rate q M β δ l < 1/2
  active : (n : ℕ) → Index M n → Prop
  centre : (n : ℕ) → Index M n → ℂ
  side : (n : ℕ) → Index M n → ℝ
  contains : (n : ℕ) → Index M n → ℂ → Prop
  r : (n : ℕ) → Index M (n+1) → ℝ
  R : (n : ℕ) → Index M (n+1) → ℝ
  pos : ∀ n i, 0 < side n i
  radii : ∀ n i, 0 < r n i ∧ 0 < R n i ∧ R n i ≤ δ * rootSide
  lt : ∀ n i, active (n+1) i → r n i < R n i
  scale : ∀ n i, side (n+1) i ≤ β * r n i
  own : ∀ n i, active n i → contains n i (centre n i)
  diam : ∀ n i b, contains n i b → ‖centre n i - b‖ ≤ 2 * side n i
  parent : ∀ n i, active (n+1) i → ∃ j, active n j ∧
    contains n j (centre (n+1) i) ∧ r n i ≤ side n j
  groups : ∀ n i b, active (n+1) i → contains (n+1) i b →
    ∃ k : Index M (n+1) → ℕ,
      (∀ j ≠ i, k j < n+1) ∧
      (∀ m < n+1, ((Finset.univ.erase i).filter fun j => k j = m).card ≤ M^(m+1)) ∧
      ∀ j ≠ i, active (n+1) j → ∃ s : ℝ, 0 < s ∧
        s / (2*q) ≤ ‖b - centre (n+1) j‖ ∧ R n j ≤ δ * l ^ k j * s ∧
        side (n+1) i ≤ δ * l ^ k j * s

namespace Geometry
variable (G : Geometry M)

def ρ : ℝ := rate G.q M G.β G.δ G.l

lemma rpos (n : ℕ) (i : Index M (n+1)) : 0 < G.r n i := (G.radii n i).1
lemma Rpos (n : ℕ) (i : Index M (n+1)) : 0 < G.R n i :=
  (G.radii n i).2.1

def Stopped (T : H →L[ℂ] H) (D : F →L[ℂ] H) : Prop :=
  ∀ n i, G.active (n+1) i →
    Correction.Half (shift T (G.centre (n+1) i)) D (G.rpos n i) (G.Rpos n i)

/-- The levelwise adjoint estimates of §8, including the zero convention. -/
def Averages (T : H →L[ℂ] H) (Z : (n : ℕ) → Index M n → H) (B L : ℝ) : Prop :=
  ∀ n i, Z n i = 0 ∨ G.active n i ∧ ‖Z n i‖ ≤ B * L^n ∧
    ‖((shift T (G.centre n i))†) (Z n i)‖ ≤ Real.sqrt 2 * G.side n i * (B * L^n)

/-- The actual error at the stopping radius, before applying the correction. -/
def error (T : H →L[ℂ] H) (n : ℕ) (i : Index M (n+1)) (x : H) : ℝ :=
  Correction.err (shift T (G.centre (n+1) i)) (G.rpos n i) x

def Corrects (T : H →L[ℂ] H) (D : F →L[ℂ] H) (n : ℕ)
    (i : Index M (n+1)) (x g : H) : Prop :=
  (¬ G.active (n+1) i → g = 0) ∧
  (G.active (n+1) i →
    ‖g‖ ≤ 5 * G.error T n i x ∧
    ‖(D†) g‖ ≤ 2 * G.R n i * G.error T n i x ∧
    ‖shift T (G.centre (n+1) i) g‖ ≤ 7 * G.R n i * G.error T n i x ∧
    ∃ u, x - g = shift T (G.centre (n+1) i) u ∧
      G.r n i * ‖u‖ ≤ 5 * G.error T n i x)

/-- The self-commutator does not change on translation. -/
lemma translate {a : ℂ} (h : (T†).comp T = T.comp (T†) + D.comp (D†)) :
    ((shift T a)†).comp (shift T a) =
    (shift T a).comp ((shift T a)†) + D.comp (D†) := by
  ext x
  have hx : (T†) (T x) = T ((T†) x) + D ((D†) x) := congrArg (fun A : H →L[ℂ] H => A x) h
  simp only [shift, map_sub, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, hx]
  simp only [RingHom.id_apply, smul_sub]
  rw [smul_comm]
  abel

theorem corrections (h : (T†).comp T = T.comp (T†) + D.comp (D†))
    (hs : G.Stopped T D) (n : ℕ) (i : Index M (n+1)) (x : H) :
    ∃ g, G.Corrects T D n i x g := by
  by_cases hi : G.active (n+1) i
  · obtain ⟨g,u,hg,hD,hA,he,hu⟩ := Correction.correction _ D (translate h)
      (G.rpos n i) (G.Rpos n i) (G.lt n i hi) (hs n i hi) x
    refine ⟨g,fun h' => False.elim (h' hi),fun _ => ⟨hg,hD,hA,u,he,?_⟩⟩
    rw [mul_comm]
    exact (le_div_iff₀ (G.rpos n i)).mp hu
  · exact ⟨0,fun _ => rfl,fun hi' => False.elim (hi hi')⟩


/-- Lemma 9.1 with true corrections, at every point and every smaller scale. -/
theorem one_step {n : ℕ} {x : H} {g : Index M (n+1) → H} {d : ℝ}
    (hg : ∀ i, G.Corrects T D n i x (g i)) (hd : 0 ≤ d)
    (herror : ∀ i, G.active (n+1) i → G.error T n i x ≤ d)
    (i : Index M (n+1)) (hi : G.active (n+1) i)
    {b : ℂ} (hb : G.contains (n+1) i b) {t : ℝ} (ht : 0 < t) (hts : t ≤ G.side (n+1) i) :
    SmallTrial T b t (x - ∑ j, g j) (G.ρ * d) := by
  obtain ⟨k,hk,hcount,hfar⟩ := G.groups n i b hi hb
  refine decay g i k hk hcount G.hq G.hδ G.hl G.hMl ht.le hd ?_ ?_
  · obtain ⟨u,he,hu⟩ := ((hg i).2 hi).2.2.2
    refine local_decay G.hβ hd ?_ (hts.trans (G.scale n i)) he
      (hu.trans (mul_le_mul_of_nonneg_left (herror i hi) (by norm_num)))
    exact (G.diam _ _ _ hb).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (G.scale n i) (by norm_num))
  · intro j hji
    have hp := G.hq
    have hα := mul_nonneg G.hδ (pow_nonneg G.hl (k j))
    by_cases hj : G.active (n+1) j
    · obtain ⟨s,hs,hsep,hR,hside⟩ := hfar j hji hj
      obtain ⟨hn,_,ha,_⟩ := (hg j).2 hj
      have he := herror j hj
      have hRpos := G.Rpos n j
      exact remote_decay G.hq hs hα hd ht.le hsep hR (hts.trans hside)
        (hn.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
        (ha.trans (mul_le_mul_of_nonneg_left he (by positivity)))
    · rw [(hg j).1 hj]
      refine ⟨0,?_⟩
      simp only [map_zero, sub_zero, norm_zero, mul_zero, add_zero]
      exact mul_nonneg (mul_nonneg (by positivity) hα) hd

theorem decay_error {n : ℕ} {x : H} {g : Index M (n+1) → H} {d : ℝ}
    (hg : ∀ i, G.Corrects T D n i x (g i)) (hd : 0 ≤ d)
    (herror : ∀ i, G.active (n+1) i → G.error T n i x ≤ d)
    (i : Index M (n+1)) (hi : G.active (n+1) i)
    {b : ℂ} (hb : G.contains (n+1) i b) {t : ℝ} (ht : 0 < t) (hts : t ≤ G.side (n+1) i) :
    Correction.err (shift T b) ht (x - ∑ j, g j) ≤ G.ρ * d := by
  obtain ⟨u,hu⟩ := G.one_step hg hd herror i hi hb ht hts
  exact (Correction.trial _ ht _ u).trans hu

/-- A recursion using the selected corrections at each level. -/
def iterate (ξ : H) (c : (n : ℕ) → Index M (n+1) → H → H) : ℕ → H
  | 0 => ξ
  | n+1 => iterate ξ c n - ∑ i, c n i (iterate ξ c n)

theorem uniform_error (v : ℕ → H) (g : (n : ℕ) → Index M (n+1) → H)
    (hrec : ∀ n, v (n+1) = v n - ∑ i, g n i)
    (hg : ∀ n i, G.Corrects T D n i (v n) (g n i)) :
    ∀ n i, G.active (n+1) i → G.error T n i (v n) ≤ G.ρ ^ n * ‖v 0‖ := by
  intro n
  induction n with
  | zero =>
    intro i _
    rw [pow_zero,one_mul]
    exact Correction.err_le_norm _ _ _
  | succ n ih =>
    intro i hi
    obtain ⟨j,hj,hb,ht⟩ := G.parent (n+1) i hi
    have hd : 0 ≤ G.ρ ^ n * ‖v 0‖ := mul_nonneg (pow_nonneg G.hρ n) (norm_nonneg (v 0))
    rw [hrec n]
    refine (G.decay_error (hg n) hd ih j hj hb (G.rpos _ _) ht).trans_eq ?_
    rw [pow_succ]
    ring

/-- The explicit inputs of the selected families suffice for the theorem.
    The sequence of primal vectors is constructed here. -/
theorem witnesses {ξ y : H} {L B : ℝ} {Z : (n : ℕ) → Index M n → H}
    (h : (T†).comp T = T.comp (T†) + D.comp (D†))
    (hs : G.Stopped T D) (hz : G.Averages T Z B L)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hlt : G.ρ * L < 1)
    (hinit : 8 * G.δ * M * G.rootSide * ‖ξ‖ < ‖(D†) ξ‖)
    (hy : Tendsto (fun n => mean (Z n)) atTop (𝓝 y)) (hyξ : 0 < (⟪y,ξ⟫_ℂ).re) :
    PairExists T := by
  choose c hc using G.corrections h hs
  let v := iterate ξ c
  let g := fun n (i : Index M (n+1)) => c n i (v n)
  have hv : ∀ n, v (n+1) = v n - ∑ i, g n i := fun _ => rfl
  have hg : ∀ n i, G.Corrects T D n i (v n) (g n i) := fun n i => hc n i (v n)
  let e : ℕ → ℝ := fun n => G.ρ ^ n * ‖ξ‖
  have he : ∀ n i, G.active (n+1) i → G.error T n i (v n) ≤ e n :=
    G.uniform_error v g hv hg
  have hepos : ∀ n, 0 ≤ e n := fun n => mul_nonneg (pow_nonneg G.hρ n) (norm_nonneg ξ)
  have hseq : ∀ n, e (n+1) ≤ G.ρ * e n := by
    intro n
    dsimp [e]
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hv' : ∀ n, v n - v (n+1) = ∑ i, g n i := fun n => by rw [hv n, sub_sub_cancel]
  have hg1 : ∀ n i, ‖g n i‖ ≤ 5 * e n := by
    intro n i
    by_cases hi : G.active (n+1) i
    · exact ((hg n i).2 hi).1.trans (mul_le_mul_of_nonneg_left (he n i hi) (by norm_num))
    · rw [(hg n i).1 hi,norm_zero]
      exact mul_nonneg (by norm_num) (hepos n)
  have hg2 : ∀ n i, ‖(D†) (g n i)‖ ≤ 2 * G.δ * G.rootSide * e n := by
    intro n i
    have hδ := G.hδ
    have hr := G.hℓ
    have hen := hepos n
    by_cases hi : G.active (n+1) i
    · have hr' := G.Rpos n i
      refine ((hg n i).2 hi).2.1.trans
        ((mul_le_mul_of_nonneg_left (he n i hi) (by positivity)).trans ?_)
      apply mul_le_mul_of_nonneg_right _ hen
      rw [mul_assoc 2 G.δ]
      exact mul_le_mul_of_nonneg_left (G.radii n i).2.2 (by norm_num)
    · rw [(hg n i).1 hi,map_zero,norm_zero]; positivity
  have hZ0 : ∀ i, SquareData T ξ (Z 0 i) ‖ξ‖ B := by
    intro i
    rcases hz 0 i with hzero | ⟨_,hn,ha⟩
    · exact Or.inl hzero
    · rw [pow_zero,mul_one] at hn ha
      exact Or.inr ⟨G.centre 0 i,G.side 0 i,G.pos _ _,
        ⟨ξ,0,by simp,le_rfl,by simp⟩,hn,ha⟩
  have hZ : ∀ n i, SquareData T (v (n+1)) (Z (n+1) i) (G.ρ * e n) (B * L^(n+1)) := by
    intro n i
    rcases hz (n+1) i with hzero | ⟨hi,hn,ha⟩
    · exact Or.inl hzero
    · refine Or.inr ⟨G.centre (n+1) i,G.side (n+1) i,G.pos _ _,?_,hn,ha⟩
      rw [hv n]
      exact (G.one_step (hg n) (hepos n) (he n) i hi (G.own _ _ hi) (G.pos _ _) le_rfl).toTrial
        (G.pos _ _).le
  obtain ⟨x,hx,hyne,ho⟩ := commutant_witnesses D v g e Z G.hM G.hρ G.hδ G.hℓ.le
    G.hMρ hL hB hlt hinit rfl (by simp [e]) hseq hv' hg1 hg2 hy hyξ hZ0 hZ
  exact ⟨x,y,hx,hyne,fun S hS => inner_eq_zero_symm.mp (ho S hS)⟩


end Geometry

open Selection Selection.Grid
variable {Q : Type*}

def par (n : ℕ) (i : Index M (n+1)) : Index M n := ((enumerate M n).symm i).1

lemma parent_count {n : ℕ} (s : Finset (Index M (n+1))) (u : Finset (Index M n))
    (h : ∀ i ∈ s, par n i ∈ u) : s.card ≤ u.card * M := by
  have hsub : s ⊆ (u ×ˢ (Finset.univ : Finset (Fin M))).map (enumerate M n).toEmbedding := by
    intro i hi
    exact Finset.mem_map.mpr ⟨(enumerate M n).symm i,
      Finset.mem_product.mpr ⟨h i hi,Finset.mem_univ _⟩,(enumerate M n).apply_symm_apply i⟩
  simpa using Finset.card_le_card hsub

/-- The number of indices sharing a last common ancestor with a given index. -/
def GroupCount (n : ℕ) (i : Index M n) (k : Index M n → ℕ) : Prop :=
  (∀ j ≠ i, k j < n) ∧
  ∀ m < n, ((Finset.univ.erase i).filter fun j => k j = m).card ≤ M^(m+1)

def liftK (n : ℕ) (i : Index M (n+1)) (k : Index M n → ℕ) (j : Index M (n+1)) : ℕ :=
  if par n j = par n i then 0 else k (par n j) + 1

lemma lift_count (n : ℕ) (i : Index M (n+1)) (k : Index M n → ℕ)
    (hc : GroupCount n (par n i) k) : GroupCount (n+1) i (liftK n i k) := by
  constructor
  · intro j _
    unfold liftK
    split
    · exact Nat.zero_lt_succ _
    · exact Nat.succ_lt_succ (hc.1 _ ‹_›)
  · intro m hm
    cases m with
    | zero =>
      refine (parent_count _ {par n i} ?_).trans (by simp)
      intro j hj
      have hh := (Finset.mem_filter.mp hj).2
      by_contra hne
      rw [Finset.mem_singleton] at hne
      simp [liftK,hne] at hh
    | succ m =>
      let u := (Finset.univ.erase (par n i)).filter fun j => k j = m
      refine (parent_count _ u ?_).trans ?_
      · intro j hj
        have hh := (Finset.mem_filter.mp hj).2
        have hne : par n j ≠ par n i := by
          intro he
          simp [liftK,he] at hh
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,
          by simpa [liftK,hne] using hh⟩
      · rw [pow_succ M (m.succ)]
        exact Nat.mul_le_mul_right _ (hc.2 m (Nat.lt_of_succ_lt_succ hm))

/-- The only geometry required from the grid consists of nesting, diameter,
    the one-step size bounds and the separation of sibling squares. -/
structure Tree (Q : Type*) (M : ℕ) (grid : Grid Q M) where
  valid : ℕ → Q → Prop
  q : ℝ
  β : ℝ
  δ : ℝ
  l : ℝ
  rootSide : ℝ
  hM : 0 < M
  hq : 0 < q
  hβ : 0 ≤ β
  hδ : 0 ≤ δ
  hδ1 : δ ≤ 1
  hl : 0 ≤ l
  hld : l ≤ δ
  hMl : (M : ℝ) * l < 1
  hℓ : 0 < rootSide
  hρ : 0 ≤ rate q M β δ l
  hMρ : (M : ℝ) * rate q M β δ l < 1/2
  active : Q → Prop
  centre : Q → ℂ
  side : Q → ℝ
  contains : Q → ℂ → Prop
  r : Q → ℝ
  R : Q → ℝ
  pos : ∀ n a, valid n a → 0 < side a
  bound : ∀ n a, valid n a → side a ≤ rootSide
  own : ∀ n a, valid n a → active a → contains a (centre a)
  diam : ∀ n a, valid n a → ∀ b, contains a b → ‖centre a - b‖ ≤ 2 * side a
  stays : ∀ n a, valid n a → ∀ k ∈ grid.cells a, valid (n+1) (grid.tile a k)
  radii : ∀ n a, valid n a → ∀ k ∈ grid.cells a, let c := grid.tile a k
    0 < r c ∧ 0 < R c ∧ R c ≤ δ * side a ∧ r c ≤ R c ∧
      side c ≤ β * r c ∧ side c ≤ l * side a ∧ (active c → r c < R c)
  nested : ∀ n a, valid n a → ∀ k ∈ grid.cells a, let c := grid.tile a k
    (active c → active a) ∧ ∀ b, contains c b → contains a b
  sep : ∀ n a, valid n a → ∀ k ∈ grid.cells a, ∀ j j' : Fin M, j ≠ j' →
    ∀ b b', contains (grid.child a k j) b → contains (grid.child a k j') b' →
        side a / (2*q) ≤ ‖b-b'‖

variable {grid : Grid Q M}


namespace Tree
variable (U : Tree Q M grid) (P : (n : ℕ) → Index M n → Q)

def GoodPath : Prop :=
  (∀ n i, U.valid n (P n i)) ∧
  ∀ n, ∃ f : Index M n → ℕ, (∀ i, f i ∈ grid.cells (P n i)) ∧
    ∀ j, P (n+1) j = grid.child (P n (par n j)) (f (par n j)) ((enumerate M n).symm j).2

lemma link (hp : U.GoodPath P) (n : ℕ) (j : Index M (n+1)) :
    ∃ k ∈ grid.cells (P n (par n j)), P (n+1) j = grid.tile (P n (par n j)) k := by
  obtain ⟨f,hf,he⟩ := hp.2 n
  exact ⟨_,(grid.perm _ ((enumerate M n).symm j).2).mapsTo (hf (par n j)),he j⟩

lemma coarsen (hp : U.GoodPath P) (n : ℕ) (j : Index M (n+1)) :
    U.R (P (n+1) j) ≤ U.δ * U.side (P n (par n j)) ∧
    U.side (P (n+1) j) ≤ U.l * U.side (P n (par n j)) ∧
    ∀ b, U.contains (P (n+1) j) b → U.contains (P n (par n j)) b := by
  obtain ⟨k,hk,he⟩ := U.link P hp n j
  rw [he]
  have h := U.radii _ _ (hp.1 n _) k hk
  exact ⟨h.2.2.1,h.2.2.2.2.2.1,(U.nested _ _ (hp.1 n _) k hk).2⟩

/-- Separation and counting at all generations from the sibling assumptions. -/
theorem ancestor (hp : U.GoodPath P) (n : ℕ) (i : Index M n) :
    ∃ k, GroupCount n i k ∧ ∀ j ≠ i, ∃ s : ℝ,
      0 < s ∧ U.side (P n i) ≤ U.l ^ (k j + 1) * s ∧
      U.side (P n j) ≤ U.l ^ (k j + 1) * s ∧ U.R (P n j) ≤ U.δ * U.l ^ k j * s ∧
      ∀ b b', U.contains (P n i) b → U.contains (P n j) b' →
      s / (2*U.q) ≤ ‖b-b'‖ := by
  induction n with
  | zero =>
    have h : ∀ j : Index M 0, j = i := by
      intro j
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      have he : M ^ 0 = 1 := pow_zero M
      omega
    exact ⟨fun _ => 0, ⟨fun j hj => False.elim (hj (h j)),fun _ h' =>
      False.elim (Nat.not_lt_zero _ h')⟩,fun j hj => False.elim (hj (h j))⟩
  | succ n ih =>
    obtain ⟨k,hk,hs⟩ := ih (par n i)
    refine ⟨liftK n i k, lift_count n i k hk,?_⟩
    intro j hji
    obtain ⟨_,hi,hi'⟩ := U.coarsen P hp n i
    obtain ⟨hR,hj,hj'⟩ := U.coarsen P hp n j
    by_cases hpar : par n j = par n i
    · simp only [liftK,hpar,ite_true,Nat.zero_add,pow_zero,pow_one,mul_one] at hR hj ⊢
      refine ⟨_,U.pos _ _ (hp.1 n (par n i)),hi,hj,hR,?_⟩
      obtain ⟨f,hf,he⟩ := hp.2 n
      have hne : ((enumerate M n).symm i).2 ≠ ((enumerate M n).symm j).2 := by
        intro h'
        exact hji ((enumerate M n).symm.injective (Prod.ext hpar h'.symm))
      rw [he i,he j,hpar]
      exact U.sep n _ (hp.1 n _) _ (hf _) _ _ hne
    · obtain ⟨s,hs',h1,h2,h3,h4⟩ := hs _ hpar
      simp only [liftK,hpar,ite_false]
      refine ⟨s,hs',hi.trans ?_,hj.trans ?_,hR.trans ?_,?_⟩
      · refine (mul_le_mul_of_nonneg_left h1 U.hl).trans_eq ?_
        rw [pow_succ U.l (k (par n j) + 1)]; ring
      · refine (mul_le_mul_of_nonneg_left h2 U.hl).trans_eq ?_
        rw [pow_succ U.l (k (par n j) + 1)]; ring
      · exact (mul_le_mul_of_nonneg_left h2 U.hδ).trans_eq (by ring)
      · exact fun b b' hb hb' => h4 b b' (hi' _ hb) (hj' _ hb')


/-- Lift the one-step sibling hypotheses to all the last-ancestor inequalities. -/
def geometry (hp : U.GoodPath P) : Geometry M where
  q := U.q
  β := U.β
  δ := U.δ
  l := U.l
  rootSide := U.rootSide
  hM := U.hM
  hq := U.hq
  hβ := U.hβ
  hδ := U.hδ
  hl := U.hl
  hMl := U.hMl
  hℓ := U.hℓ
  hρ := U.hρ
  hMρ := U.hMρ
  active n i := U.active (P n i)
  centre n i := U.centre (P n i)
  side n i := U.side (P n i)
  contains n i := U.contains (P n i)
  r n i := U.r (P (n+1) i)
  R n i := U.R (P (n+1) i)
  pos n i := U.pos _ _ (hp.1 n i)
  radii := by
    intro n i
    obtain ⟨k,hk,he⟩ := U.link P hp n i
    rw [he]
    have h := U.radii _ _ (hp.1 n _) k hk
    exact ⟨h.1,h.2.1,h.2.2.1.trans
      (mul_le_mul_of_nonneg_left (U.bound _ _ (hp.1 n _)) U.hδ)⟩
  lt := by
    intro n i
    obtain ⟨k,hk,he⟩ := U.link P hp n i
    rw [he]
    exact (U.radii _ _ (hp.1 n _) k hk).2.2.2.2.2.2
  scale := by
    intro n i
    obtain ⟨k,hk,he⟩ := U.link P hp n i
    rw [he]
    exact (U.radii _ _ (hp.1 n _) k hk).2.2.2.2.1
  own n i := U.own _ _ (hp.1 n i)
  diam n i := U.diam _ _ (hp.1 n i)
  parent := by
    intro n i hi
    obtain ⟨k,hk,he⟩ := U.link P hp n i
    refine ⟨par n i,?_,(U.coarsen P hp n i).2.2 _ (U.own _ _ (hp.1 _ i) hi),?_⟩
    · rw [he] at hi
      exact (U.nested _ _ (hp.1 n _) k hk).1 hi
    · rw [he]
      have h := U.radii _ _ (hp.1 n _) k hk
      exact h.2.2.2.1.trans (h.2.2.1.trans (mul_le_of_le_one_left
        (U.pos _ _ (hp.1 n _)).le U.hδ1))
  groups := by
    intro n i b _ hb
    obtain ⟨k,hcount,hfar⟩ := U.ancestor P hp (n+1) i
    refine ⟨k,hcount.1,hcount.2,?_⟩
    intro j hji hj
    obtain ⟨s,hs,h1,_,hR,hsep⟩ := hfar j hji
    refine ⟨s,hs,hsep b _ hb (U.own _ _ (hp.1 _ j) hj),hR,h1.trans ?_⟩
    rw [pow_succ,mul_comm (U.l ^ k j)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right U.hld
      (pow_nonneg U.hl _)) hs.le

def atLevel {n : ℕ} (a : Level Q M) (ha : a.1 = n) (i : Index M n) : Q :=
  a.2 ((finCongr (congrArg (M ^ ·) ha.symm)) i)

local instance realHilbert : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

omit [CompleteSpace H] in
lemma atLevel_average (Z : Q → H) {n : ℕ} (a : Level Q M) (ha : a.1 = n) :
    mean (fun i => Z (atLevel a ha i)) = average Z a := by
  subst n
  rfl

lemma follows_atLevel {n : ℕ} (a b : Level Q M) (ha : a.1 = n) (hb : b.1 = n+1)
    (hf : grid.Follows a b) :
    ∃ f : Index M n → ℕ, (∀ i, f i ∈ grid.cells (atLevel a ha i)) ∧
      ∀ j, atLevel b hb j = grid.child (atLevel a ha (par n j)) (f (par n j))
        ((enumerate M n).symm j).2 := by
  subst n
  obtain ⟨f,hf,rfl⟩ := hf
  exact ⟨f,hf,fun j => rfl⟩

/-- Order inequality at every nonempty stopped child, without a choice of grid. -/
def Stops (T : H →L[ℂ] H) (D : F →L[ℂ] H) : Prop :=
  ∀ n a, U.valid n a → ∀ k ∈ grid.cells a, let c := grid.tile a k
    U.active c → ∀ hr : 0 < U.r c, ∀ hR : 0 < U.R c,
      Correction.Half (shift T (U.centre c)) D hr hR

lemma stopped (hp : U.GoodPath P) (hs : U.Stops T D) :
    (U.geometry P hp).Stopped T D := by
  intro n i hi
  obtain ⟨k,hk,he⟩ := U.link P hp n i
  have h' : ∀ c : Q, c = grid.tile (P n (par n i)) k → U.active c →
      ∀ hr : 0 < U.r c, ∀ hR : 0 < U.R c, Correction.Half (shift T (U.centre c)) D hr hR := by
    rintro _ rfl
    exact hs n _ (hp.1 n _) k hk
  exact h' _ he hi _ _


/-- Main bridge: combine Proposition 8.2, the geometric count, the operator
    correction lemma and all the estimates of §9. Neither of the two
    limiting vectors nor any convergent sequence is an input. -/
theorem hyperinvariant (ξ : H) (root : Q) (Z : Q → H) {B L : ℝ}
    (h : (T†).comp T = T.comp (T†) + D.comp (D†))
    (hs : U.Stops T D)
    (hB : 0 < B) (hL : 0 < L) (hLM : L ^ 2 < (M : ℝ))
    (hlt : rate U.q M U.β U.δ U.l * L < 1)
    (hinit : 8 * U.δ * M * U.rootSide * ‖ξ‖ < ‖(D†) ξ‖)
    (hc : grid.Consistent Z) (ha : U.valid 0 root) (hp : 0 < (⟪ξ, Z root⟫_ℂ).re)
    (hbound : ∀ n a, U.valid n a → ‖Z a‖ ≤ B * L ^ n)
    (hcap : ∀ n a, U.valid n a → (⟪ξ, Z a⟫_ℂ).re ≤ 1)
    (him : ∀ n a, U.valid n a → (⟪ξ, Z a⟫_ℂ).im = 0)
    (hadj : ∀ n a, U.valid n a → Z a = 0 ∨ U.active a ∧
       ‖((shift T (U.centre a))†) (Z a)‖ ≤ Real.sqrt 2 * U.side a * (B * L^n)) :
    HasHyperinvariant T := by
  obtain ⟨path,y,_,hgood,_,hy,hyp,_,_⟩ :=
    grid.complex_selection Z U.valid ξ root hB hL hLM hc ha hp U.stays hbound hcap him
  let V := fun n => atLevel (path n) (hgood n).1.1
  have hV : U.GoodPath V := by
    constructor
    · intro n i
      exact (hgood n).1.2 _
    · intro n
      exact follows_atLevel (path n) (path (n+1)) (hgood n).1.1 (hgood (n+1)).1.1 (hgood n).2
  let z := fun n (i : Index M n) => Z (V n i)
  have hy' : Tendsto (fun n => mean (z n)) atTop (𝓝 y) := by
    exact hy.congr (fun n => (atLevel_average Z (path n) (hgood n).1.1).symm)
  have hyξ : 0 < (⟪y,ξ⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
    exact (half_pos hp).trans_le hyp
  have hAv : (U.geometry V hV).Averages T z B L := by
    intro n i
    have hi := hV.1 n i
    rcases hadj n _ hi with hzero | ⟨hia,hest⟩
    · exact Or.inl hzero
    · exact Or.inr ⟨hia,hbound _ _ hi,hest⟩
  exact (orthogonal_pair_iff_hyperinvariant T).mp
    ((U.geometry V hV).witnesses h (U.stopped V hV hs) hAv hL.le hB.le hlt hinit hy' hyξ)


/- Finite additivity of the approximants passes to their norm limits. -/
omit [CompleteSpace H] in
lemma limit_consistent {W : ℕ → Q → H} {Z : Q → H}
    (hW : ∀ m, grid.Consistent (W m))
    (hZ : ∀ a, Tendsto (fun m => W m a) atTop (𝓝 (Z a))) :
    grid.Consistent Z := by
  intro a
  have hh : Tendsto (fun m => ∑ k ∈ grid.cells a, W m (grid.tile a k)) atTop
      (𝓝 (∑ k ∈ grid.cells a, Z (grid.tile a k))) :=
    tendsto_finsetSum _ (fun k _ => hZ (grid.tile a k))
  have ht := hh.congr (fun m => hW m a)
  exact tendsto_nhds_unique ht ((hZ a).const_smul ((grid.cells a).card : ℝ))

open Stopping

def ScalarStops (T : H →L[ℂ] H) (ξ : H) (E : Set ℂ) (n₀ : ℕ) : Prop :=
  ∀ n a, U.valid n a → ∀ k ∈ grid.cells a, let c := grid.tile a k
    U.active c → ∃ i j : ℕ, n₀ ≤ i ∧ i ≤ j ∧ U.centre c ∈ E ∧
      U.r c = rad j ∧ U.R c = rad i ∧
      weight T ξ j (U.centre c) ≤ weight T ξ i (U.centre c) / 128

lemma stops_of_comparison {ξ : H} {E : Set ℂ} {n₀ : ℕ}
    (hcomp : Comparison T ξ D E n₀) (ht : U.ScalarStops T ξ E n₀) :
    U.Stops T D := by
  intro n a ha k hk c hact
  obtain ⟨i,j,hi,hj,hc,hr,hR,hsmall⟩ := ht n a ha k hk hact
  change U.r c = rad j at hr
  change U.R c = rad i at hR
  rw [hr,hR]
  exact fun _ _ => half_at_stop _ _ hcomp hi hj hc hsmall

/-- A version starting with the comparison of §6, scalar stopping tests, and
    the local limit information of §7. A common sequence of evaluation radii
    is used for all squares. Additivity is only required before passage to the
    limit. The quantities mass a are normalized areas. -/
theorem from_comparison (ξ : H) (root : Q) (W : ℕ → Q → H) (mass : Q → ℝ)
    {E : Set ℂ} {n₀ : ℕ} {B L : ℝ}
    (h : (T†).comp T = T.comp (T†) + D.comp (D†))
    (hcomp : Comparison T ξ D E n₀) (ht : U.ScalarStops T ξ E n₀)
    (hB : 0 < B) (hL : 0 < L) (hLM : L ^ 2 < (M : ℝ))
    (hinit : 8 * U.δ * M * U.rootSide * ‖ξ‖ < ‖(D†) ξ‖)
    (ha : U.valid 0 root) (hp : 0 < mass root) (hmass : ∀ a, mass a ≤ 1)
    (hW : ∀ m, grid.Consistent (W m))
    (havg : ∀ a, ∃ Z : H, Tendsto (fun m => W m a) atTop (𝓝 Z) ∧
      ⟪ξ,Z⟫_ℂ = (mass a : ℂ) ∧ (¬ U.active a → Z = 0) ∧
      ∀ n, U.valid n a → ‖Z‖ ≤ B * L^n ∧
        ‖((shift T (U.centre a))†) Z‖ ≤ Real.sqrt 2 * U.side a * (B * L^n)) :
    HasHyperinvariant T := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast U.hM
  have hle : L ≤ (M : ℝ) := by nlinarith
  have hlt : rate U.q M U.β U.δ U.l * L < 1 := by
    linarith only [mul_le_mul_of_nonneg_left hle U.hρ,U.hMρ]
  choose Z hZ using havg
  have hcons := limit_consistent hW (fun a => (hZ a).1)
  refine U.hyperinvariant ξ root Z h (U.stops_of_comparison hcomp ht)
    hB hL hLM hlt hinit hcons ha ?_ ?_ ?_ ?_ ?_
  · simpa only [(hZ root).2.1,Complex.ofReal_re] using hp
  · exact fun n a hv => ((hZ a).2.2.2 n hv).1
  · intro n a _
    rw [(hZ a).2.1, Complex.ofReal_re]
    exact hmass a
  · intro n a _
    rw [(hZ a).2.1, Complex.ofReal_im]
  · intro n a hv
    by_cases hac : U.active a
    · exact Or.inr ⟨hac, ((hZ a).2.2.2 n hv).2⟩
    · exact Or.inl ((hZ a).2.2.1 hac)

end Tree
end Hyponormal.Bridge
