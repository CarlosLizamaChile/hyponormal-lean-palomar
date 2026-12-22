module

public import Hyponormal.Endgame
public import Hyponormal.Gaussian
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section


/-! # The rank-one branch of Sections 2, 4, 6 and 7

We produce a scalar-domain factor from the hypothesis on the range of
the self-commutator. The determinant below is the actual determinant on
the one-dimensional space. Both inequalities at two radii and the dual
estimate hold with constant one. None of these steps requires the
infinite-dimensional determinant or its harmonicity.
-/
open Filter Topology MeasureTheory
open scoped InnerProductSpace InnerProduct ComplexConjugate
noncomputable section
namespace Hyponormal.ScalarDefect
open ContinuousLinearMap Correction Selection.Stopping

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
local notation "Col" => (ℂ →L[ℂ] H)

lemma adjoint_column (D : Col) (x : H) : adjoint D x = ⟪D 1, x⟫_ℂ := by
  rw [← adjoint_inner_right D, RCLike.inner_apply, map_one, mul_one]

/-- A concrete rank-one factor, including the nonzero vector used in the selection. -/
theorem factor {T : Op} (ht : IsHyponormal T) (hr : RankOne T) :
    ∃ D : Col, D 1 ≠ 0 ∧ commutator T = D.comp (adjoint D) := by
  obtain ⟨F,hF,_⟩ := commutator_factor ht
  obtain ⟨e,he,h⟩ := hr
  have hm : e ∈ LinearMap.range (commutator T).toLinearMap := by
    rw [h]
    exact Submodule.subset_span (Set.mem_singleton e)
  obtain ⟨x,hx⟩ := hm
  change commutator T x = e at hx
  let t := ‖adjoint F x‖
  have ht0 : t ≠ 0 := by
    intro h0
    have hz : adjoint F x = 0 := norm_eq_zero.mp h0
    rw [hF, mul_apply_eq_comp, hz, map_zero] at hx
    exact he hx.symm
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  let v := (t : ℂ)⁻¹ • e
  let D : Col := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hd (c : ℂ) : D c = c • v := rfl
  have hd1 : D 1 = v := by rw [hd,one_smul]
  refine ⟨D,hd1 ▸ ?_,?_⟩
  · exact smul_ne_zero (inv_ne_zero htc) he
  have hxx : ⟪x,e⟫_ℂ = (t : ℂ)^2 := by
    rw [← hx,hF,mul_apply_eq_comp,← adjoint_inner_left F,inner_self_eq_norm_sq_to_K]
    rfl
  apply ContinuousLinearMap.ext
  intro y
  have hmem : commutator T y ∈ Submodule.span ℂ {e} := by
    rw [← h]
    exact ⟨y,rfl⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hei : ⟪e,y⟫_ℂ = c * (t : ℂ)^2 := by
    calc
      _ = ⟪x,commutator T y⟫_ℂ := by
        rw [← hx,hF,mul_apply_eq_comp,mul_apply_eq_comp,← adjoint_inner_right F,← adjoint_inner_left F]
      _ = _ := by rw [← hc,inner_smul_right,hxx]
  rw [comp_apply,adjoint_column,hd1,hd,← hc]
  unfold v
  rw [inner_smul_left,hei,map_inv₀,Complex.conj_ofReal,smul_smul]
  congr 1
  field_simp

variable (A : H →L[ℂ] H) (D : ℂ →L[ℂ] H) {t r R : ℝ}

lemma residual_complex (ht : 0 < t) (x : H) :
    ⟪x, residual A ht x⟫_ℂ = (↑(err A ht x ^ 2) : ℂ) := by
  let y := minimizer A ht x
  have h : x = residual A ht x + A y := by rw [residual_apply,sub_add_cancel]
  calc
    _ = ⟪residual A ht x + A y, residual A ht x⟫_ℂ := by congr 1
    _ = _ := by
      rw [inner_add_left,← adjoint_inner_right A,normal_equation,inner_self_eq_norm_sq_to_K,
        ← Complex.coe_smul,inner_smul_right,show minimizer A ht x = y from rfl,
        inner_self_eq_norm_sq_to_K,err_sq]
      simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,y,mul_pow]
      rfl

/-- The defect form reduces to the scalar weight. -/
lemma defect_one (ht : 0 < t) : defectOp A D ht 1 = ↑(b A ht (D 1)) := by
  rw [defectOp_apply,adjoint_column,residual_complex,Complex.real_smul,mul_one,b,
    Complex.ofReal_add]

lemma defect_apply (ht : 0 < t) (c : ℂ) :
    defectOp A D ht c = (b A ht (D 1)) • c := by
  calc
    _ = defectOp A D ht (c • (1:ℂ)) := by rw [smul_eq_mul,mul_one]
    _ = _ := by rw [map_smul, defect_one, Complex.real_smul, smul_eq_mul, mul_comm]

lemma defect_form_eq (ht : 0 < t) (c : ℂ) :
    ⟪defectOp A D ht c, c⟫_ℝ = b A ht (D 1) * ‖c‖^2 := by
  rw [defect_apply,real_inner_smul_left,real_inner_self_eq_norm_sq]

def entry (A : H →L[ℂ] H) (D : ℂ →L[ℂ] H) (ht : 0 < t) := b A ht (D 1) / t^2

theorem J_scalar (ht : 0 < t) (c : ℂ) :
    J A D ht c = entry A D ht • c := by
  apply smul_right_injective ℂ (sq_pos_of_pos ht).ne'
  dsimp only
  rw [← defect_is_scaled_J,defect_apply,smul_smul,entry,mul_div_cancel₀ _ (sq_pos_of_pos ht).ne']

/-- The ordinary determinant on the one-dimensional defect space. -/
theorem determinant (ht : 0 < t) :
    LinearMap.det (J A D ht).toLinearMap = (entry A D ht : ℂ) := by
  have h : (J A D ht).toLinearMap =
      (entry A D ht : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
    apply LinearMap.ext
    intro c
    change J A D ht c = (entry A D ht : ℂ) • c
    rw [J_scalar,Complex.real_smul,smul_eq_mul]
  rw [h,LinearMap.det_smul, LinearMap.det_id,Module.finrank_self,pow_one,mul_one]

lemma entry_form (ht : 0 < t) : ⟪J A D ht 1,1⟫_ℝ = entry A D ht := by
  rw [J_scalar,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_one,one_pow,mul_one]

theorem entry_bounds (ht : 0 < t) :
    1 ≤ entry A D ht ∧ entry A D ht ≤ 1 + ‖D 1‖^2 / t^2 := by
  have hp := sq_pos_of_pos ht
  unfold entry b
  rw [add_div, div_self hp.ne']
  exact ⟨le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hp.le),
    add_le_add le_rfl (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (err_nonneg A ht _) (err_le_norm A ht _) 2) hp.le)⟩

/-- Monotonicity of b at arbitrary positive radii, with no cyclicity restriction. -/
lemma b_mono (hr : 0 < r) (hR : 0 < R) (h : r ≤ R) (x : H) :
    b A hr x ≤ b A hR x := by
  have h₁ := minimum A hr x (minimizer A hR x)
  have h₂ := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg (minimizer A hR x)))
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) 2
  unfold b
  rw [err_sq A hR,residual_apply]
  exact add_le_add (pow_le_pow_left₀ hr.le h 2) (h₁.trans (add_le_add le_rfl h₂))

/-- Two-radius estimate for the actual one-dimensional determinant. -/
theorem determinant_bounds (hr : 0 < r) (hR : 0 < R) (h : r ≤ R) :
    let d := fun (s : ℝ) (hs : 0 < s) => (LinearMap.det (J A D hs).toLinearMap).re
    1 ≤ d r hr ∧ d r hr ≤ 1 + ‖D 1‖^2 / r^2 ∧ r^2 * d r hr ≤ R^2 * d R hR := by
  simp only [determinant,Complex.ofReal_re]
  refine ⟨(entry_bounds A D hr).1,(entry_bounds A D hr).2,?_⟩
  rw [entry,entry,mul_div_cancel₀ _ (sq_pos_of_pos hr).ne',
    mul_div_cancel₀ _ (sq_pos_of_pos hR).ne']
  exact b_mono A hr hR h _

/-- In rank one the comparison in Proposition 6.1 is an equality
with constant one, and does not require a good set or dyadic scales. -/
theorem comparison_eq (hr : 0 < r) (hR : 0 < R) (c : ℂ) :
    ⟪defectOp A D hr c,c⟫_ℝ =
      (b A hr (D 1) / b A hR (D 1)) * ⟪defectOp A D hR c,c⟫_ℝ := by
  rw [defect_form_eq,defect_form_eq,← mul_assoc,div_mul_cancel₀ _ (b_pos A hR _).ne']

theorem comparison (T : Op) (E : Set ℂ) (n : ℕ) :
    Comparison T (D 1) D E n := by
  intro i _ j _ a _ c
  rw [comparison_eq (point T a) D (rad_pos j) (rad_pos i) c]
  change weight T (D 1) j a / weight T (D 1) i a * _ ≤ _
  rw [mul_assoc]
  have hw := weight_pos T (D 1) j a
  have hw' := weight_pos T (D 1) i a
  have hp : 0 ≤ ⟪defectOp (point T a) D (rad_pos i) c, c⟫_ℝ := by
    rw [defect_form_eq]
    exact mul_nonneg hw'.le (sq_nonneg _)
  exact le_mul_of_one_le_left (mul_nonneg (div_nonneg hw.le hw'.le) hp) (by norm_num)

/-- The inverse entry uses the commutator identity. -/
theorem dual_eq
    (h : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D))
    (ht : 0 < t) :
    ⟪invJ A D ht 1,1⟫_ℝ = 1 / ⟪J A D ht 1,1⟫_ℝ := by
  have hj := (show 0 < (1:ℝ) by norm_num).trans_le (entry_bounds A D ht).1
  rw [entry_form, eq_div_iff hj.ne', mul_comm, ← real_inner_smul_left]
  rw [← J_scalar, J_invJ _ _ h, real_inner_self_eq_norm_sq, norm_one, one_pow]

/-- Constant field h(a) = 1, normalized and bounded, with the exact dual entry. -/
theorem dual_field {ι : Type*} [TopologicalSpace ι]
    (h : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D)) (z : ι → ℂ) :
    ∃ f : ι → ℂ, Continuous f ∧ (∀ a, ‖f a‖ = 1 ∧ ⟪(1:ℂ),f a⟫_ℂ = 1) ∧
      ∀ a (r : ℝ) (hr : 0 < r),
        ⟪invJ (shift A (z a)) D hr (f a), f a⟫_ℝ =
          1 / ⟪J (shift A (z a)) D hr 1,1⟫_ℝ := by
  refine ⟨fun _ => 1,continuous_const,fun _ => ⟨norm_one,?_⟩,?_⟩
  · rw [RCLike.inner_apply,map_one,mul_one]
  · exact fun a _ hr => dual_eq _ D (shift_commutator A D h (z a)) hr

/-- An immediate consequence for the actual Bochner limits, with no dual-field
or inverse-form hypotheses. Here ℓ denotes the first dyadic side length. -/
theorem averages {ι : Type*} [MeasurableSpace ι] [TopologicalSpace ι]
    [SecondCountableTopology ι] [OpensMeasurableSpace ι]
    {μ : Measure ι} [IsFiniteMeasure μ] {ℓ m : ℝ}
    (hc : (adjoint A).comp A = A.comp (adjoint A) + D.comp (adjoint D))
    (hℓ : 0 < ℓ) (hm : 0 < m) (mass : μ.real Set.univ ≤ 1)
    {z : ι → ℂ} (cz : Continuous z) (bz : ∀ a, ‖z a‖ ≤ Real.sqrt 2 * ℓ)
    (gauss : Correction.Gaussian μ (fun a => shift A (z a)) hℓ)
    (initial : ∀ a, m ≤ b (shift A (z a)) hℓ (D 1))
    (slow : ∀ a (n : ℕ), b (shift A (z a)) (radius_pos hℓ n) (D 1) * (4/9 : ℝ) ≤
      b (shift A (z a)) (radius_pos hℓ (n+1)) (D 1)) :
    let P := fun a => shift A (z a)
    let q : ι → H := fun _ => D 1
    let B := 21 * Real.sqrt (32 / m)
    (∀ f : ι → ℂ, AEStronglyMeasurable f μ → (∀ a, ‖f a‖ ≤ 1) →
      ∃ Z : H, Tendsto (weighted μ P q hℓ f) atTop (𝓝 Z) ∧ ‖Z‖ ≤ B) ∧
    (∃ Z : H, Tendsto (fun n => ∫ a, field P q hℓ n a ∂μ) atTop (𝓝 Z) ∧ ‖Z‖ ≤ B ∧
      ⟪D 1, Z⟫_ℂ = (μ.real Set.univ : ℂ) ∧ ‖adjoint A Z‖ ≤ Real.sqrt 2 * ℓ * B) := by
  refine Correction.averages A D hc hℓ hm mass cz bz gauss
    (h := fun _ => 1) continuous_const 1 norm_one ?_ initial slow ?_
  · intro a
    rw [RCLike.inner_apply,map_one,mul_one]
  · intro a n
    rw [dual_eq _ D (shift_commutator A D hc (z a)), entry_form]
    exact div_le_div_of_nonneg_right (by norm_num)
      (zero_le_one.trans (entry_bounds _ _ _).1)

/-- Two elementary assertions of Lemma 4.1. These hold independently
of the defect rank under the choice ξ = D e in the paper. -/
theorem potential_bounds (x : H) (ht : 0 < t) (hle : t ≤ 1) :
    -Real.log (1 + ‖x‖^2) ≤ -Real.log (b A ht x) ∧
      -Real.log (b A ht x) ≤ Real.log (1 / t^2) := by
  rw [one_div,Real.log_inv]
  constructor
  · apply neg_le_neg
    apply Real.log_le_log (b_pos _ _ _)
    unfold b
    exact add_le_add (by nlinarith)
      (pow_le_pow_left₀ (err_nonneg _ _ _) (err_le_norm _ _ _) 2)
  · exact neg_le_neg (Real.log_le_log (sq_pos_of_pos ht)
      (le_add_of_nonneg_right (sq_nonneg _)))

theorem potential_mono (x : H) (hr : 0 < r) (hR : 0 < R) (h : r ≤ R) :
    -Real.log (b A hR x) ≤ -Real.log (b A hr x) :=
  neg_le_neg (Real.log_le_log (b_pos A hr x) (b_mono A hr hR h x))

/-- Zero remainder k = log det J - log j. -/
theorem k_zero (ht : 0 < t) :
    Real.log (LinearMap.det (J A D ht).toLinearMap).re - Real.log ⟪J A D ht 1,1⟫_ℝ = 0 := by
  rw [determinant,Complex.ofReal_re,entry_form,sub_self]

/-! ### Linking planar estimates with actual cell averages

The measure of a cell is c times dm restricted to S = E ∩ Q, where
c is the reciprocal of the area of Q. All cells use the same dyadic
index in W. This is necessary for consistency before convergence.
-/
namespace Cells
open scoped NNReal ENNReal
open Hyponormal.Selection

variable (T : H →L[ℂ] H)

/-- The planar square-resolvent estimate restricted to dyadic radii. -/
def SquareEstimate (T : H →L[ℂ] H) : Prop :=
  ∀ k, Average.SquareBound Hyponormal.Gaussian.area (point T) (rad_pos k)

theorem estimate_of_planar
    (hg : ∀ k, Average.SquareBound Hyponormal.Gaussian.area
      (Hyponormal.A T) (rad_pos k)) : SquareEstimate T := by
  have ha : Hyponormal.A T = point T := by
    funext a
    ext x
    exact A_apply T a x
  rwa [SquareEstimate,← ha]

def μ (c : ℝ≥0) (S : Set ℂ) : Measure ℂ := c • Hyponormal.Gaussian.area.restrict S

def W (T : H →L[ℂ] H) (x : H) (n : ℕ) (c : ℝ≥0) (S : Set ℂ) :=
  ∫ a, resolvent (point T a) (rad_pos n) x ∂(μ c S)

variable {k : ℕ} {c : ℝ≥0} {S : Set ℂ}

lemma restrict_id (hs : MeasurableSet S) : (μ c S).restrict S = μ c S := by
  rw [μ,Measure.restrict_smul,Measure.restrict_restrict hs,Set.inter_self]

theorem gauss (hg : SquareEstimate T) (hc : (c:ℝ) * rad k ^ 2 ≤ 4) (S : Set ℂ) :
    Correction.Gaussian (μ c S) (point T) (rad_pos k) := by
  apply gaussian_of_square_bound c _ hc
  intro n
  have eq : radius (rad k) n = rad (k+n) := (rad_mul k n).symm
  have h : ∀ t (ht : 0 < t), t = rad (k+n) →
      Average.SquareBound (Hyponormal.Gaussian.area.restrict S) (point T) ht := by
    rintro _ _ rfl
    exact Hyponormal.Gaussian.restrict_square_bound _ _ (hg (k+n)) S
  exact h _ (radius_pos (rad_pos k) n) eq

theorem integrable (hg : SquareEstimate T) [IsFiniteMeasure (μ c S)]
    (x : H) (n : ℕ) :
    Integrable (fun a => resolvent (point T a) (rad_pos n) x) (μ c S) := by
  have h := (Hyponormal.Gaussian.restrict_square_bound _ _ (hg n) S x).1
  apply MemLp.integrable (q:=2) (by norm_num)
  rw [μ,ENNReal.smul_def]
  exact h.smul_measure ENNReal.coe_ne_top

theorem on_cell (hg : SquareEstimate T) (hc : (c:ℝ) * rad k ^ 2 ≤ 4) (hs : MeasurableSet S)
    (o : ℂ) :
    Correction.Gaussian ((μ c S).comap (Subtype.val : S → ℂ))
      (fun a : S => shift (point T o) (a.val-o)) (rad_pos k) := by
  simp only [shift_point]
  intro n w hw
  let g := fun a : ℂ => (rad k * radius (rad k) n *
    ‖resolvent (point T a) (radius_pos (rad_pos k) n) w‖)^2
  have h := gauss T hg hc S n w hw
  change Integrable (g ∘ Subtype.val) ((μ c S).comap (Subtype.val : S → ℂ)) ∧
    (∫ a : S, g a.val ∂(μ c S).comap Subtype.val) ≤ 4
  rw [← (MeasurableEmbedding.subtypeVal hs).integrable_map_iff,
    map_comap_subtypeVal hs,integral_subtype_comap hs, restrict_id hs]
  exact h

lemma local_mass (hs : MeasurableSet S) :
    (μ c S).comap (Subtype.val : S → ℂ) Set.univ = μ c S Set.univ := by
  have h := map_comap_subtypeVal hs (μ c S)
  rw [restrict_id hs] at h
  have q := congrArg (fun ν : Measure ℂ => ν Set.univ) h
  change Measure.map Subtype.val ((μ c S).comap (Subtype.val : S → ℂ)) Set.univ = _ at q
  rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, Set.preimage_univ] at q
  exact q

lemma point_comm (h : commutator T = D.comp (adjoint D)) (o : ℂ) :
    (adjoint (point T o)).comp (point T o) =
      (point T o).comp (adjoint (point T o)) + D.comp (adjoint D) := by
  have hh : (adjoint T).comp T = T.comp (adjoint T) + D.comp (adjoint D) := by
    rw [commutator, sub_eq_iff_eq_add, add_comm] at h
    exact h
  have hn : (adjoint (-T)).comp (-T) = (-T).comp (adjoint (-T)) + D.comp (adjoint D) := by
    rw [map_neg,neg_comp,comp_neg,neg_neg,neg_comp,comp_neg,neg_neg,hh]
  have hpoint : point T o = shift (-T) o := by unfold point shift; abel
  rw [hpoint]
  exact shift_commutator (-T) D hn o

/-- Comparison across one dyadic step, in the normalization of the Bochner lemma. -/
lemma slow_step (x : H) (a : ℂ)
    (hs : ∀ i ≥ k, Real.exp (-(1:ℝ)/1000) * weight T x i a ≤ weight T x (i+1) a)
    (n : ℕ) :
    b (point T a) (radius_pos (rad_pos k) n) x * (4/9 : ℝ) ≤
      b (point T a) (radius_pos (rad_pos k) (n+1)) x := by
  have aux (i : ℕ) :
      b (point T a) (radius_pos (rad_pos k) i) x = weight T x (k+i) a := by
    have same (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (e : u = v) :
        b (point T a) hu x = b (point T a) hv x := by subst u; rfl
    exact same _ _ _ (rad_pos (k+i)) (rad_mul k i).symm
  rw [aux,aux,← Nat.add_assoc,mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (weight_pos T x (k+n) a).le)
    (hs _ (Nat.le_add_right k n))
  exact le_trans (by norm_num) (Real.add_one_le_exp _)

lemma common_radius (x : H) (n k : ℕ) (a : ℂ) :
    resolvent (point T a) (radius_pos (rad_pos k) n) x =
    resolvent (point T a) (rad_pos (n+k)) x := by
  have same (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (e : u = v) :
      resolvent (point T a) hu x = resolvent (point T a) hv x := by subst u; rfl
  exact same _ _ _ _ (by rw [Nat.add_comm n k,rad_mul]; rfl)

theorem local_average (hcmt : commutator T = D.comp (adjoint D))
    (hg : SquareEstimate T) (hc : (c:ℝ) * rad k ^ 2 ≤ 4) (hs : MeasurableSet S)
    [IsFiniteMeasure (μ c S)] (hmass : (μ c S).real Set.univ ≤ 1) (o : ℂ)
    (hd : ∀ a ∈ S, ‖a-o‖ ≤ Real.sqrt 2 * rad k)
    (hslow : ∀ a ∈ S, ∀ i ≥ k,
      Real.exp (-(1:ℝ)/1000) * weight T (D 1) i a ≤ weight T (D 1) (i+1) a)
    {m : ℝ} (hm : 0 < m) (hinit : ∀ a ∈ S, m ≤ weight T (D 1) k a) :
    ∃ Z : H, Tendsto (fun n => W T (D 1) n c S) atTop (𝓝 Z) ∧
      ⟪D 1,Z⟫_ℂ = ((μ c S).real Set.univ : ℂ) ∧
      ‖Z‖ ≤ 21 * Real.sqrt (32 / m) ∧
      ‖adjoint (point T o) Z‖ ≤ Real.sqrt 2 * rad k * (21 * Real.sqrt (32 / m)) := by
  let ν := (μ c S).comap (Subtype.val : S → ℂ)
  have he : ν Set.univ = μ c S Set.univ := local_mass hs
  have hm' : ν.real Set.univ = (μ c S).real Set.univ := by rw [measureReal_def,he]; rfl
  have : IsFiniteMeasure ν := (isFiniteMeasure_iff ν).mpr (he ▸ measure_lt_top _ _)
  let z : S → ℂ := fun a => a.val-o
  have hz : Continuous z := continuous_subtypeVal.sub continuous_const
  have h := averages (point T o) D (point_comm D T hcmt o) (rad_pos k) hm (μ := ν)
    (hm'.trans_le hmass) hz (fun a => hd a a.property) (on_cell T hg hc hs o)
    (by intro a; unfold z; rw [shift_point]; exact hinit a a.property)
    (by intro a n; unfold z; rw [shift_point]; exact slow_step T (D 1) a (hslow a a.property) n)
  obtain ⟨Z,hZ,hb,hmz,hb'⟩ := h.2
  rw [hm'] at hmz
  refine ⟨Z,(tendsto_add_atTop_iff_nat k).mp ?_, hmz, hb, hb'⟩
  apply hZ.congr'
  refine Eventually.of_forall (fun n => ?_)
  simp only [field,z,shift_point,common_radius]
  rw [integral_subtype_comap hs (fun a => resolvent (point T a) (rad_pos (n+k)) (D 1)),
    restrict_id hs]
  rfl

end Cells
end Hyponormal.ScalarDefect
