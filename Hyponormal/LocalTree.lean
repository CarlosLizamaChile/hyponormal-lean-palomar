module

public import Hyponormal.RankOne

@[expose] public section


/-! # From the planar estimate and local dual field to the final tree

This module works in arbitrary defect rank. The input Scheme consists of
scalar and geometric data. In particular it contains neither vector
averages nor a limiting pair. Each set S a is the part of the good set
in one square. The measures are normalized restrictions of dA/π.
-/

open Filter Topology MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace InnerProduct NNReal ENNReal
noncomputable section
namespace Hyponormal.LocalTree
open Correction Selection Selection.Stopping ScalarDefect.Cells

attribute [local instance] InnerProductSpace.complexToReal

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The field is only required to be continuous on the common set E.
Values chosen off E are immaterial for all the integrals. -/
structure Dual (T : H →L[ℂ] H) (D : F →L[ℂ] H) (e : F) (E : Set ℂ) (N : ℕ) where
  h : ℂ → F
  cont : ContinuousOn h E
  normalized : ∀ a ∈ E, ⟪e,h a⟫_ℂ = 1
  inv : ∀ a ∈ E, ∀ i ≥ N,
    ⟪invJ (point T a) D (rad_pos i) (h a),h a⟫_ℝ ≤
      32 / ⟪J (point T a) D (rad_pos i) e,e⟫_ℝ

/-- For each square, dA/π is restricted to S and multiplied by c.
The measure partition is counted with repetitions of tiles on the
finest grid. The retained weight is required for a *single* step. -/
structure Scheme (T : H →L[ℂ] H) (ξ : H) (E : Set ℂ) (N : ℕ) where
  Q : Type
  M : ℕ
  grid : Grid Q M
  tree : Bridge.Tree Q M grid
  root : Q
  index : Q → ℕ
  S : Q → Set ℂ
  c : Q → ℝ≥0
  budget : 2048 < (M : ℝ)
  small : 8 * tree.δ * M * tree.rootSide < ‖ξ‖
  start : tree.valid 0 root
  first : ∀ a, tree.valid 0 a → a = root
  parent : ∀ n a, tree.valid (n+1) a →
    ∃ p, tree.valid n p ∧ ∃ i ∈ grid.cells p, grid.tile p i = a
  pos : 0 < (μ (c root) (S root)).real Set.univ
  cap : ∀ a, μ (c a) (S a) Set.univ ≤ 1
  normalization : ∀ a, (c a : ℝ) * rad (index a) ^ 2 ≤ 4
  measurable : ∀ a, MeasurableSet (S a)
  subset : ∀ a, S a ⊆ E
  inactive : ∀ a, ¬tree.active a → S a = ∅
  side : ∀ a, tree.side a = rad (index a)
  tail : ∀ a, N ≤ index a
  diam : ∀ a, ∀ z ∈ S a, ‖z-tree.centre a‖ ≤ Real.sqrt 2 * rad (index a)
  stop : tree.ScalarStops T ξ E N
  retain : ∀ n p, tree.valid n p → ∀ i ∈ grid.cells p, ∀ z ∈ S (grid.tile p i),
    z ∈ S p ∧ weight T ξ (index p) z / 2048 ≤ weight T ξ (index (grid.tile p i)) z
  partition : ∀ a, ∑ i ∈ grid.cells a, μ (c (grid.tile a i)) (S (grid.tile a i)) =
    ((grid.cells a).card : ℝ≥0) • μ (c a) (S a)

variable {T : H →L[ℂ] H} {D : F →L[ℂ] H} {e : F} {E : Set ℂ} {N : ℕ} {ξ : H}

namespace Scheme
variable (g : Scheme T ξ E N)

theorem level (n : ℕ) (a : g.Q) (ha : g.tree.valid n a) (z : ℂ) (hz : z ∈ g.S a) :
    rad (g.index g.root)^2 / 2048^n ≤ weight T ξ (g.index a) z := by
  induction n generalizing a with
  | zero =>
    rw [g.first a ha, pow_zero,div_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  | succ n ih =>
    obtain ⟨p,hp,i,hi,rfl⟩ := g.parent n a ha
    obtain ⟨hpz,h⟩ := g.retain n p hp i hi z hz
    rw [pow_succ (2048:ℝ), ← div_div]
    exact (div_le_div_of_nonneg_right (ih p hp hpz) (by norm_num)).trans h

theorem mass_bound (a : g.Q) : (μ (g.c a) (g.S a)).real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (g.cap a)).trans_eq ENNReal.toReal_one

theorem finite (a : g.Q) : IsFiniteMeasure (μ (g.c a) (g.S a)) :=
  (isFiniteMeasure_iff _).mpr ((g.cap a).trans_lt ENNReal.one_lt_top)

end Scheme

/-- Pointwise integrand at a common absolute radius, independent of the cell. -/
def Y (T : H →L[ℂ] H) (D : F →L[ℂ] H) (f : ℂ → F) (n : ℕ) (a : ℂ) :=
  resolvent (point T a) (rad_pos n) (D (f a))

def mean (T : H →L[ℂ] H) (D : F →L[ℂ] H) (f : ℂ → F) (n : ℕ)
    (c : ℝ≥0) (S : Set ℂ) := ∫ a, Y T D f n a ∂μ c S

theorem consistent (hE : IsCompact E) (f : Dual T D e E N) (g : Scheme T (D e) E N)
    (n : ℕ) : g.grid.Consistent (fun a => mean T D f.h n (g.c a) (g.S a)) := by
  have cp : Continuous (point T) := (continuous_id.smul continuous_const).sub continuous_const
  have cy : ContinuousOn (Y T D f.h n) E :=
    ((continuous_resolvent (rad_pos n)).comp cp).continuousOn.clm_apply
      (D.continuous.comp_continuousOn f.cont)
  have hi (a : g.Q) : Integrable (Y T D f.h n) (μ (g.c a) (g.S a)) := by
    have := g.finite a
    have hi : IntegrableOn (Y T D f.h n) E (μ (g.c a) (g.S a)) :=
      cy.integrableOn_compact hE
    have hr : (μ (g.c a) (g.S a)).restrict E = μ (g.c a) (g.S a) := by
      rw [μ,Measure.restrict_smul,Measure.restrict_restrict hE.measurableSet,
        Set.inter_eq_right.mpr (g.subset a)]
    rwa [IntegrableOn,hr] at hi
  intro a
  unfold mean
  rw [← integral_finsetSum_measure (μ := fun i =>
    μ (g.c (g.grid.tile a i)) (g.S (g.grid.tile a i))) (fun i _ => hi _),
    g.partition,integral_smul_nnreal_measure]
  simp only [Nat.cast_smul_eq_nsmul]

lemma comm_shift (hc : commutator T = D.comp (adjoint D)) (o : ℂ) :
    (adjoint (point T o)).comp (point T o) =
      (point T o).comp (adjoint (point T o)) + D.comp (adjoint D) := by
  have hh : (adjoint T).comp T = T.comp (adjoint T) + D.comp (adjoint D) := by
    rw [commutator,sub_eq_iff_eq_add,add_comm] at hc
    exact hc
  have hn : (adjoint (-T)).comp (-T) = (-T).comp (adjoint (-T)) + D.comp (adjoint D) := by
    rw [map_neg,neg_comp,comp_neg,neg_neg,neg_comp,comp_neg,neg_neg,hh]
  have hpoint : point T o = shift (-T) o := by unfold point shift; abel
  rw [hpoint]
  exact shift_commutator (-T) D hn o

variable (hcmt : commutator T = D.comp (adjoint D)) (hg : SquareEstimate T)
  (he : ‖e‖ = 1)
  (hslow : ∀ a ∈ E, ∀ i ≥ N,
    Real.exp (-(1:ℝ)/1000) * weight T (D e) i a ≤ weight T (D e) (i+1) a)
  (f : Dual T D e E N) (g : Scheme T (D e) E N)

include hcmt hg he hslow in
/-- This uses all the operator estimates for the local limit. The planar
measure is passed to the subtype S a to avoid any regularity requirement
on f outside the good set. -/
theorem cell (f : Dual T D e E N) (a : g.Q) {m : ℝ} (hm : 0 < m)
    (hb : ∀ z ∈ g.S a, m ≤ weight T (D e) (g.index a) z) :
    ∃ Z : H, Tendsto (fun n => mean T D f.h n (g.c a) (g.S a)) atTop (𝓝 Z) ∧
      ⟪D e,Z⟫_ℂ = ((μ (g.c a) (g.S a)).real Set.univ : ℂ) ∧
      ‖Z‖ ≤ 21 * Real.sqrt (32 / m) ∧
      ‖adjoint (point T (g.tree.centre a)) Z‖ ≤
        Real.sqrt 2 * g.tree.side a * (21 * Real.sqrt (32 / m)) := by
  let S := g.S a
  let c := g.c a
  let o := g.tree.centre a
  let k := g.index a
  let ν := (μ c S).comap (Subtype.val : S → ℂ)
  have hν : ν Set.univ = μ c S Set.univ := local_mass (g.measurable a)
  have hm' : ν.real Set.univ = (μ c S).real Set.univ := by rw [measureReal_def,hν]; rfl
  have : IsFiniteMeasure ν :=
    (isFiniteMeasure_iff ν).mpr (hν.trans_lt ((g.cap a).trans_lt ENNReal.one_lt_top))
  let z : S → ℂ := fun b => b.val-o
  have hz : Continuous z := continuous_subtypeVal.sub continuous_const
  have hf : Continuous (fun b : S => f.h b.val) :=
    f.cont.comp_continuous continuous_subtypeVal (fun b => g.subset a b.property)
  have h := Correction.averages (point T o) D (comm_shift hcmt o) (rad_pos k) hm (μ := ν)
    (hm'.trans_le (g.mass_bound a)) hz (fun b => g.diam a b b.property)
    (on_cell T hg (g.normalization a) (g.measurable a) o) hf e he
    (fun b => f.normalized _ (g.subset a b.property))
    (by intro b; unfold z; rw [shift_point]; exact hb b b.property)
    (by
      intro b n
      unfold z
      rw [shift_point]
      exact slow_step T (D e) b
        (fun i hi => hslow _ (g.subset a b.property) i ((g.tail a).trans hi)) n)
    (by
      intro b n
      unfold z
      rw [shift_point]
      have inv : ∀ r (hr : 0 < r), r = rad (k+n) →
          ⟪invJ (point T b.val) D hr (f.h b.val),f.h b.val⟫_ℝ ≤
            32 / ⟪J (point T b.val) D hr e,e⟫_ℝ := by
        rintro _ _ rfl
        exact f.inv _ (g.subset a b.property) _ ((g.tail a).trans (Nat.le_add_right _ n))
      exact inv _ _ (rad_mul k n).symm)
  obtain ⟨Z,hZ,hb',hmz,hadj⟩ := h.2
  rw [hm'] at hmz
  rw [g.side a]
  refine ⟨Z,(tendsto_add_atTop_iff_nat k).mp ?_,hmz,hb',hadj⟩
  apply hZ.congr'
  refine Eventually.of_forall (fun n => ?_)
  simp only [field,z,shift_point,common_radius]
  rw [integral_subtype_comap (g.measurable a)
    (fun b => resolvent (point T b) (rad_pos (n+k)) (D (f.h b))),
    restrict_id (g.measurable a)]
  rfl

def B (k : ℕ) : ℝ := 21 * Real.sqrt 32 / rad k

lemma B_pos (k : ℕ) : 0 < B k := by
  have h := rad_pos k
  unfold B
  positivity

lemma B_scale (k n : ℕ) :
    21 * Real.sqrt (32 / (rad k ^ 2 / 2048 ^ n)) =
      B k * (Real.sqrt 2048) ^ n := by
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 32), ← mul_div_assoc, level_factor]
  rfl

include hcmt hg he hslow in
theorem limits (a : g.Q) :
    ∃ Z : H, Tendsto (fun n => mean T D f.h n (g.c a) (g.S a)) atTop (𝓝 Z) ∧
      ⟪D e,Z⟫_ℂ = ((μ (g.c a) (g.S a)).real Set.univ : ℂ) ∧
      (¬ g.tree.active a → Z = 0) ∧
      ∀ n, g.tree.valid n a →
        ‖Z‖ ≤ B (g.index g.root) * Real.sqrt 2048 ^ n ∧
        ‖adjoint (Pairing.shift T (g.tree.centre a)) Z‖ ≤
          Real.sqrt 2 * g.tree.side a * (B (g.index g.root) * Real.sqrt 2048 ^ n) := by
  obtain ⟨Z,hZ,hpair,-,-⟩ := cell hcmt hg he hslow g f a
    (sq_pos_of_pos (rad_pos (g.index a)))
    (fun _ _ => le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨Z,hZ,hpair,?_,?_⟩
  · intro hi
    apply tendsto_nhds_unique hZ
    simp only [mean,g.inactive a hi,μ,Measure.restrict_empty,smul_zero,integral_zero_measure]
    exact tendsto_const_nhds
  · intro n hn
    have pos := rad_pos (g.index g.root)
    obtain ⟨Z',hZ',-,hu,hv⟩ := cell hcmt hg he hslow g f a
      (by positivity : 0 < rad (g.index g.root)^2 / (2048:ℝ)^n) (g.level n a hn)
    rw [B_scale] at hu hv
    rw [tendsto_nhds_unique hZ hZ']
    exact ⟨hu,hv⟩

/-- The planar estimate, the ordinary Schur hypotheses and the scalar
geometry imply hyperinvariance. All local vector averages, the common
approximants and their consistency have been derived. -/
theorem from_cells (hcomm : commutator T = D.comp (adjoint D))
    (hg : ∀ k, Average.SquareBound Hyponormal.Gaussian.area (Hyponormal.A T) (rad_pos k))
    (he : ‖e‖ = 1) (hE : IsCompact E)
    (hslow : ∀ a ∈ E, ∀ i ≥ N,
      Real.exp (-(1:ℝ)/1000) * weight T (D e) i a ≤ weight T (D e) (i+1) a)
    (hcomp : Comparison T (D e) D E N) (f : Dual T D e E N)
    (g : Scheme T (D e) E N) : HasHyperinvariant T := by
  have hx : 0 < ‖D e‖ := by
    have hd := g.tree.hδ
    have hr := g.tree.hℓ
    exact lt_of_le_of_lt (by positivity) g.small
  have hinit : 8 * g.tree.δ * g.M * g.tree.rootSide * ‖D e‖ < ‖adjoint D (D e)‖ := by
    have h := real_inner_le_norm (adjoint D (D e)) e
    rw [adj_inner,real_inner_self_eq_norm_mul_norm,he,mul_one] at h
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right g.small hx) h
  have hc : (adjoint T).comp T = T.comp (adjoint T) + D.comp (adjoint D) := by
    rw [commutator,sub_eq_iff_eq_add,add_comm] at hcomm
    exact hcomm
  exact g.tree.from_comparison (D e) g.root
    (fun n a => mean T D f.h n (g.c a) (g.S a))
    (fun a => (μ (g.c a) (g.S a)).real Set.univ)
    hc hcomp g.stop (B_pos (g.index g.root)) (show 0 < Real.sqrt 2048 by positivity)
    (by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2048)]; exact g.budget)
    hinit g.start g.pos g.mass_bound (consistent hE f g)
    (limits hcomm (estimate_of_planar T hg) he hslow f g)

/-- The real inverse form in Dual is exact for the constant field in rank one. -/
def scalarDual {C : ℂ →L[ℂ] H} (hC : commutator T = C.comp (adjoint C))
    (E : Set ℂ) (N : ℕ) : Dual T C 1 E N where
  h := fun _ => 1
  cont := continuousOn_const
  normalized := by intro a _; rw [RCLike.inner_apply,map_one,mul_one]
  inv := by
    intro a _ i _
    rw [ScalarDefect.dual_eq _ _ (point_comm C T hC a),ScalarDefect.entry_form]
    exact div_le_div_of_nonneg_right (by norm_num)
      (zero_le_one.trans (ScalarDefect.entry_bounds _ _ _).1)

/-- Further reduction specific to the rank-one assertion in Theorem 1.2.
No form comparison, dual estimate, or operator-valued input to the
geometric construction is required beyond the displayed scalar weights. -/
theorem rank_one_pair (ht : IsHyponormal T) (hr : RankOne T)
    (hg : ∀ k, Average.SquareBound Hyponormal.Gaussian.area (Hyponormal.A T) (rad_pos k))
    (good : Transitive T → ∀ ξ : H, ξ ≠ 0 → ∃ E : Set ℂ, ∃ N : ℕ, IsCompact E ∧
      (∀ a ∈ E, ∀ i ≥ N, Real.exp (-(1:ℝ)/1000) * weight T ξ i a ≤ weight T ξ (i+1) a) ∧
      Nonempty (Scheme T ξ E N)) : PairExists T := by
  by_contra h
  obtain ⟨C,hC,hc⟩ := ScalarDefect.factor ht hr
  obtain ⟨E,N,hE,hs,⟨d⟩⟩ := good (transitive_of_no_pair h) (C 1) hC
  exact h ((orthogonal_pair_iff_hyperinvariant T).mpr (from_cells hc hg norm_one hE hs
    (ScalarDefect.comparison C T E N) (scalarDual hc E N) d))

end Hyponormal.LocalTree
