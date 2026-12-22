module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-!
# Section 4. The resolvent calculation

The identities live in an arbitrary associative unital ring (e.g. an algebra
of operator-valued functions). Use B = A*, E = D*, s = w w̄. To work in
one endomorphism algebra take D = C^(1/2) on the whole space, extending the
factor on the support of C by zero. J then acts as the identity on the kernel.
No commutation of G with H, or of A with B, is assumed.

The derivations below are algebraic. Existence of the smooth resolvents
and the analytic interpretation of the derivations are separate questions.
-/

namespace Hyponormal.Determinant

variable {R : Type*} [Ring R]

/-- Relations at the level of the two regularized inverses. -/
structure Pair (R : Type*) [Ring R] where
  A : R
  B : R
  D : R
  E : R
  s : R
  G : R
  H : R
  central : ∀ z, s * z = z * s
  defect : B * A = A * B + D * E
  G_left : G * (B * A + s) = 1
  G_right : (B * A + s) * G = 1
  H_left : H * (A * B + s) = 1
  H_right : (A * B + s) * H = 1

/-- The product rule, without any commutativity requirement. -/
def Leibniz (δ : R →+ R) : Prop := ∀ x y, δ (x * y) = δ x * y + x * δ y

theorem Leibniz.at_one {δ : R →+ R} (h : Leibniz δ) : δ 1 = 0 := by
  have e := h 1 1
  simp only [mul_one, one_mul] at e
  exact add_left_cancel (show δ 1 + δ 1 = δ 1 + 0 by rw [add_zero]; exact e.symm)

/-- Differentiate a genuine two-sided inverse. -/
theorem Leibniz.inverse {δ : R →+ R} (h : Leibniz δ) {x y : R}
    (hl : y * x = 1) (hr : x * y = 1) : δ y = -(y * δ x * y) := by
  have e := h x y
  rw [hr, h.at_one] at e
  have f := congrArg (fun z => y * z) e.symm
  rw [mul_add, ← mul_assoc, ← mul_assoc, hl, one_mul, mul_zero] at f
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact f)

namespace Pair

variable (p : Pair R)

def J : R := 1 + p.E * p.H * p.D
def L : R := 1 - p.E * p.G * p.D
def P : R := p.E * p.G * p.B * p.D

theorem resolvent_left : p.G * p.D * p.E * p.H = p.H - p.G := by
  have e : p.D * p.E = (p.B * p.A + p.s) - (p.A * p.B + p.s) := by
    rw [p.defect]
    noncomm_ring
  rw [mul_assoc p.G p.D p.E, e, mul_sub, sub_mul, p.G_left, one_mul,
      mul_assoc, p.H_right, mul_one]

theorem resolvent_right : p.H * p.D * p.E * p.G = p.H - p.G := by
  have e : p.D * p.E = (p.B * p.A + p.s) - (p.A * p.B + p.s) := by
    rw [p.defect]
    noncomm_ring
  rw [mul_assoc p.H p.D p.E, e, mul_sub, sub_mul, p.H_left, one_mul,
      mul_assoc, p.G_right, mul_one]

theorem left_factor : p.L * p.E * p.H = p.E * p.G := by
  calc
    _ = p.E * (p.H - p.G * p.D * p.E * p.H) := by unfold L; noncomm_ring
    _ = _ := by rw [p.resolvent_left, sub_sub_cancel]

theorem right_factor : p.H * p.D * p.L = p.G * p.D := by
  calc
    _ = (p.H - p.H * p.D * p.E * p.G) * p.D := by unfold L; noncomm_ring
    _ = _ := by rw [p.resolvent_right, sub_sub_cancel]

theorem LJ : p.L * p.J = 1 := by
  rw [J, mul_add, mul_one, ← mul_assoc, ← mul_assoc, p.left_factor]
  exact sub_add_cancel _ _

theorem JL : p.J * p.L = 1 := by
  rw [J, add_mul, one_mul, mul_assoc p.E p.H p.D, mul_assoc p.E,
      p.right_factor, ← mul_assoc p.E p.G p.D]
  exact sub_add_cancel _ _

theorem intertwine : p.G * p.B = p.B * p.H := by
  have e : p.B * (p.A * p.B + p.s) = (p.B * p.A + p.s) * p.B := by
    rw [mul_add, add_mul, p.central, mul_assoc]
  calc
    _ = p.G * (p.B * (p.A * p.B + p.s)) * p.H := by
      rw [mul_assoc p.G, mul_assoc p.B, p.H_right, mul_one]
    _ = _ := by rw [e, ← mul_assoc p.G, p.G_left, one_mul]

theorem defect_AGA : 1 - p.A * p.G * p.B = p.s * p.H := by
  rw [mul_assoc, p.intertwine, ← mul_assoc]
  have e := p.H_right
  rw [add_mul] at e
  rw [← e, add_sub_cancel_left]

/-- A direction gives values on generators only. The product rule determines
its values on both resolvents, J, L and P. -/
structure Direction (δ : R →+ R) (a b t : R) : Prop where
  rule : Leibniz δ
  A : δ p.A = a
  B : δ p.B = b
  D : δ p.D = 0
  E : δ p.E = 0
  s : δ p.s = t

namespace Direction

variable {p} {δ : R →+ R} {a b t : R} (h : p.Direction δ a b t)

include h

theorem G : δ p.G = -(p.G * (b * p.A + p.B * a + t) * p.G) := by
  rw [h.rule.inverse p.G_left p.G_right, map_add, h.rule p.B p.A, h.A, h.B, h.s]

theorem H : δ p.H = -(p.H * (a * p.B + p.A * b + t) * p.H) := by
  rw [h.rule.inverse p.H_left p.H_right, map_add, h.rule p.A p.B, h.A, h.B, h.s]

theorem current :
    p.L * δ p.J = -(p.E * p.G * (a * p.B + p.A * b + t) * p.H * p.D) := by
  unfold J
  rw [map_add, h.rule.at_one, zero_add, h.rule, h.rule, h.D, h.E,
      zero_mul, zero_add, mul_zero, add_zero, h.H, ← p.left_factor]
  noncomm_ring

theorem auxiliary :
    δ p.P = p.E * (-(p.G * (b * p.A + p.B * a + t) * p.G) * p.B + p.G * b) * p.D := by
  unfold P
  rw [h.rule, h.rule, h.rule, h.E, h.D, h.B, h.G]
  noncomm_ring

end Direction

theorem current_a {da : R →+ R} (ha : p.Direction da 1 0 0) :
    p.L * da p.J = -(p.E * p.G * p.G * p.B * p.D) := by
  rw [ha.current, one_mul, mul_zero, add_zero, add_zero,
      mul_assoc (p.E * p.G) p.B p.H, ← p.intertwine, ← mul_assoc (p.E * p.G)]

theorem current_s {ds : R →+ R} (hs : p.Direction ds 0 0 1) :
    p.L * ds p.J = -(p.E * p.G * p.H * p.D) := by
  rw [hs.current, zero_mul, mul_zero, zero_add, zero_add, mul_one]

theorem potential_a {da ds : R →+ R} (ha : p.Direction da 1 0 0)
    (hs : p.Direction ds 0 0 1) : p.L * da p.J = ds p.P := by
  rw [p.current_a ha, hs.auxiliary]
  noncomm_ring

theorem potential_abar {dbar ds : R →+ R} (hb : p.Direction dbar 0 1 0)
    (hs : p.Direction ds 0 0 1) : dbar p.P = -(p.s * (p.L * ds p.J)) := by
  rw [hb.auxiliary, p.current_s hs]
  calc
    _ = p.E * p.G * (1 - p.A * p.G * p.B) * p.D := by noncomm_ring
    _ = _ := by rw [p.defect_AGA, ← mul_assoc (p.E * p.G) p.s, ← p.central]; noncomm_ring

/-- The two terms which arise on differentiating E G H D. -/
def correction : R := p.E * p.G * p.G * p.H * p.D + p.E * p.G * p.H * p.H * p.D

theorem derivative_a_current {da dbar : R →+ R} (ha : p.Direction da 1 0 0)
    (hb : p.Direction dbar 0 1 0) :
    dbar (p.L * da p.J) = p.E * p.G * p.H * p.D - p.s * p.correction := by
  have e : p.A * p.G * p.B = 1 - p.s * p.H := by
    rw [← p.defect_AGA, sub_sub_cancel]
  calc
    _ = p.E * p.G * p.A * p.G * (p.G * p.B) * p.D +
        p.E * p.G * p.G * p.A * p.G * p.B * p.D - p.E * p.G * p.G * p.D := by
      rw [p.current_a ha, map_neg, hb.rule, hb.rule, hb.rule, hb.rule,
          hb.D, hb.E, hb.G, hb.B]
      noncomm_ring
    _ = p.E * p.G * (p.A * p.G * p.B) * p.H * p.D +
        p.E * p.G * p.G * (p.A * p.G * p.B) * p.D - p.E * p.G * p.G * p.D := by
      rw [p.intertwine]
      noncomm_ring
    _ = _ := by
      rw [e, mul_sub, mul_sub, ← mul_assoc (p.E * p.G) p.s, ← p.central,
          ← mul_assoc (p.E * p.G * p.G) p.s, ← p.central, correction]
      noncomm_ring

theorem current_t {dt : R →+ R} {t : R} (ht : p.Direction dt 0 0 t)
    (hc : ∀ z, t * z = z * t) :
    p.L * dt p.J = -(t * (p.E * p.G * p.H * p.D)) := by
  rw [ht.current, zero_mul, mul_zero, zero_add, zero_add, ← hc]
  noncomm_ring

theorem derivative_kernel {dt : R →+ R} {t : R} (ht : p.Direction dt 0 0 t)
    (hc : ∀ z, t * z = z * t) :
    dt (p.E * p.G * p.H * p.D) = -(t * p.correction) := by
  rw [ht.rule, ht.rule, ht.rule, ht.D, ht.E, ht.G, ht.H]
  simp only [zero_mul, mul_zero, zero_add, add_zero, mul_neg, neg_mul,
    ← mul_assoc, ← hc, correction]
  noncomm_ring

/-- Equation (4.5), formally, including the differentiation in w.
The direction data only prescribe first derivatives of A, B, D, E and s.
This proof expands both divergences, so commutation of mixed derivatives
is not an additional hypothesis. -/
theorem divergence {da dbar dw dwbar : R →+ R} {w v : R}
    (ha : p.Direction da 1 0 0) (hb : p.Direction dbar 0 1 0)
    (hw : p.Direction dw 0 0 v) (hv : p.Direction dwbar 0 0 w)
    (hvw : v * w = p.s) (hdv : dwbar v = 1)
    (cw : ∀ z, w * z = z * w) (cv : ∀ z, v * z = z * v) :
    dbar (p.L * da p.J) + dwbar (p.L * dw p.J) = 0 := by
  rw [p.derivative_a_current ha hb, p.current_t hw cv, map_neg, hv.rule, hdv,
      p.derivative_kernel hv cw, mul_neg, ← mul_assoc v w, hvw]
  noncomm_ring

theorem derivative_L {δ : R →+ R} (h : Leibniz δ) (x : R) :
    p.J * δ (p.L * x) = δ x - δ p.J * p.L * x := by
  rw [h, h.inverse p.LJ p.JL, mul_add, ← mul_assoc p.J p.L, p.JL, one_mul,
      neg_mul, mul_neg, ← mul_assoc p.J, ← mul_assoc p.J, ← mul_assoc p.J,
      p.JL, one_mul]
  noncomm_ring

/-- The operator identity used before applying Cauchy--Schwarz. -/
theorem mixed_second {da dbar dw dwbar : R →+ R} {w v : R}
    (ha : p.Direction da 1 0 0) (hb : p.Direction dbar 0 1 0)
    (hw : p.Direction dw 0 0 v) (hv : p.Direction dwbar 0 0 w)
    (hvw : v * w = p.s) (hdv : dwbar v = 1)
    (cw : ∀ z, w * z = z * w) (cv : ∀ z, v * z = z * v) :
    dbar (da p.J) + dwbar (dw p.J) =
      dbar p.J * p.L * da p.J + dwbar p.J * p.L * dw p.J := by
  have e := congrArg (fun z => p.J * z) (p.divergence ha hb hw hv hvw hdv cw cv)
  rw [mul_add, p.derivative_L hb.rule, p.derivative_L hv.rule, mul_zero] at e
  apply sub_eq_zero.mp
  rw [← e]
  noncomm_ring

end Pair

noncomputable section

open scoped InnerProductSpace

/-- Scalar inequality for the two columns after the square-root substitution.
Here y models J^(1/2)e and x, z model J^(-1/2) times the differentiated columns. -/
theorem column_inequality {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (x z y : F) :
    0 ≤ ‖y‖ ^ 2 * (‖x‖ ^ 2 + ‖z‖ ^ 2) -
      (‖⟪y, x⟫_ℂ‖ ^ 2 + ‖⟪y, z⟫_ℂ‖ ^ 2) := by
  rw [sub_nonneg, mul_add]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

namespace Reflection

/-- Euclidean square length in the plane pair. -/
def square (x : ℂ × ℂ) : ℝ := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

lemma square_continuous : Continuous square :=
  (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)

lemma square_pos {x : ℂ × ℂ} (h : x ≠ 0) : 0 < square x := by
  unfold square
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun hh => h (Prod.ext h₁ hh)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h₂))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h₁)) (sq_nonneg _)

lemma parallelogram (x y : ℂ × ℂ) :
    square (x + y) + square (x - y) = 2 * (square x + square y) := by
  simp only [square, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  ring

/-- Local consequence of the spherical mean value property. In each open
neighbourhood of x there is a nontrivial antipodal pair whose mean is no
greater than the centre value. This is a local input, not a boundary bound. -/
def MeanPairs (f : ℂ × ℂ → ℝ) (U : Set (ℂ × ℂ)) : Prop :=
  ∀ x ∈ U, ∀ V : Set (ℂ × ℂ), IsOpen V → x ∈ V →
    ∃ y : ℂ × ℂ, y ≠ 0 ∧ x + y ∈ V ∧ x - y ∈ V ∧
      f (x + y) + f (x - y) ≤ 2 * f x

/-- Minimum principle derived from the local pair property. Among minimizers
choose one with maximal square length and apply the parallelogram law. -/
theorem minimum {f : ℂ × ℂ → ℝ} {K U : Set (ℂ × ℂ)} {c : ℝ}
    (hk : IsCompact K) (hu : IsOpen U) (hsub : U ⊆ K) (hc : ContinuousOn f K)
    (hm : MeanPairs f U) (hb : ∀ x ∈ K, x ∉ U → c ≤ f x) (z : ℂ × ℂ) (hz : z ∈ K) :
    c ≤ f z := by
  obtain ⟨m, hmk, hmin⟩ := hk.exists_isMinOn ⟨z, hz⟩ hc
  let S := {x ∈ K | f x ≤ f m}
  have hs : IsCompact S :=
    hk.of_isClosed_subset (hk.isClosed.isClosed_le hc continuousOn_const) (fun _ h => h.1)
  obtain ⟨x, hx, hmax⟩ := hs.exists_isMaxOn ⟨m, hmk, le_rfl⟩ square_continuous.continuousOn
  have hxu : x ∉ U := by
    intro h
    obtain ⟨y, hy, hp, hn, hsum⟩ := hm x h U hu h
    have hpm : f m ≤ f (x + y) := hmin (hsub hp)
    have hnm : f m ≤ f (x - y) := hmin (hsub hn)
    have hxm : f x ≤ f m := hx.2
    have ep : square (x + y) ≤ square x := hmax ⟨hsub hp, by linarith⟩
    have en : square (x - y) ≤ square x := hmax ⟨hsub hn, by linarith⟩
    linarith only [ep, en, parallelogram x y, square_pos hy]
  exact le_trans (hb x hx.1 hxu) (le_trans hx.2 (hmin hz))

open Real

/-- The reflection of w in Re w = l. -/
def mirror (l : ℝ) (w : ℂ) : ℂ := ⟨2*l-w.re, w.im⟩

lemma mirror_continuous (l : ℝ) : Continuous (mirror l) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.sub Complex.continuous_re).prodMk Complex.continuous_im)

lemma mirror_norm {w : ℂ} {l : ℝ} (hl : 0 < l) (hw : w.re ≤ l) :
    l ≤ ‖mirror l w‖ ∧ ‖w‖ ≤ ‖mirror l w‖ := by
  have h₁ : (mirror l w).re = 2*l-w.re := rfl
  have h₂ : (mirror l w).im = w.im := rfl
  constructor
  · exact le_trans (by rw [h₁]; linarith) (Complex.re_le_norm (mirror l w))
  · have m := Complex.sq_norm_sub_sq_re (mirror l w)
    rw [h₁, h₂] at m
    nlinarith [Complex.sq_norm_sub_sq_re w, mul_nonneg hl.le (sub_nonneg.mpr hw),
      norm_nonneg (mirror l w)]

lemma mirror_wall {w : ℂ} {l : ℝ} (hw : w.re = l) : mirror l w = w := by
  apply Complex.ext
  · change 2*l-w.re = w.re
    linarith
  · rfl

/-- Below V is log det J. We use the max norm for the outer truncation.
It only changes the shape of the boundary at infinity. -/
def gap (V : ℂ → ℝ → ℝ) (l : ℝ) (x : ℂ × ℂ) : ℝ :=
  2 * log ‖mirror l x.2‖ - 2 * log ‖x.2‖ - V x.1 ‖x.2‖ + V x.1 ‖mirror l x.2‖

def barrier (V : ℂ → ℝ → ℝ) (l η : ℝ) (x : ℂ × ℂ) : ℝ :=
  gap V l x - η * log ‖x.2‖

def closedCut (B l δ : ℝ) : Set (ℂ × ℂ) :=
  {x | ‖x‖ ≤ B ∧ x.2.re ≤ l ∧ δ ≤ ‖x.2‖}

def openCut (B l δ : ℝ) : Set (ℂ × ℂ) :=
  {x | ‖x‖ < B ∧ x.2.re < l ∧ δ < ‖x.2‖}

lemma cut_compact (B l δ : ℝ) : IsCompact (closedCut B l δ) := by
  have eq : closedCut B l δ =
      Metric.closedBall (0 : ℂ × ℂ) B ∩
        ({x : ℂ × ℂ | x.2.re ≤ l} ∩ {x : ℂ × ℂ | δ ≤ ‖x.2‖}) := by
    ext x
    simp [closedCut, Metric.mem_closedBall]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right
    ((isClosed_le (Complex.continuous_re.comp continuous_snd) continuous_const).inter
      (isClosed_le continuous_const continuous_snd.norm))

lemma cut_open (B l δ : ℝ) : IsOpen (openCut B l δ) := by
  change IsOpen ({x : ℂ × ℂ | ‖x‖ < B} ∩
    ({x : ℂ × ℂ | x.2.re < l} ∩ {x : ℂ × ℂ | δ < ‖x.2‖}))
  exact (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd.norm))

/-- Inputs for a scalar function V(a,r). The last condition is local, e.g.
it follows from spherical means for the reflected harmonic functions. -/
structure Input (V : ℂ → ℝ → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ a r, 0 < r → 0 ≤ V a r
  growth : ∀ a r, 0 < r → r ≤ 1 → V a r + 2 * log r ≤ c
  decay : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ a r, 0 < r → B ≤ max ‖a‖ r → V a r ≤ ε
  cont : ContinuousOn (fun y : ℂ × ℝ => V y.1 y.2) {y | 0 < y.2}
  means : ∀ l η, 0 < l → 0 < η →
    MeanPairs (barrier V l η) {x | x.2.re < l ∧ 0 < ‖x.2‖}

namespace Input
variable {V : ℂ → ℝ → ℝ} {c l δ η B : ℝ} (h : Input V c)

include h

lemma barrier_cont (hl : 0 < l) (hd : 0 < δ) :
    ContinuousOn (barrier V l η) (closedCut B l δ) := by
  have hw : ∀ x ∈ closedCut B l δ, 0 < ‖x.2‖ :=
    fun _ hx => lt_of_lt_of_le hd hx.2.2
  have hw' : ∀ x ∈ closedCut B l δ, 0 < ‖mirror l x.2‖ :=
    fun _ hx => lt_of_lt_of_le hl (mirror_norm hl hx.2.1).1
  have mw : Continuous (fun x : ℂ × ℂ => ‖mirror l x.2‖) :=
    ((mirror_continuous l).comp continuous_snd).norm
  have lw := continuous_snd.norm.continuousOn.log (fun x hx => (hw x hx).ne')
  have lw' := mw.continuousOn.log (fun x hx => (hw' x hx).ne')
  have vw := h.cont.comp (continuous_fst.prodMk continuous_snd.norm).continuousOn
    (show Set.MapsTo (fun x : ℂ × ℂ => (x.1, ‖x.2‖)) (closedCut B l δ) {y | 0 < y.2} from hw)
  have vw' := h.cont.comp (continuous_fst.prodMk mw).continuousOn
    (show Set.MapsTo (fun x : ℂ × ℂ => (x.1, ‖mirror l x.2‖)) (closedCut B l δ)
      {y | 0 < y.2} from hw')
  exact ((((continuousOn_const.mul lw').sub (continuousOn_const.mul lw)).sub vw).add vw').sub
    (continuousOn_const.mul lw)

lemma gap_lower {x : ℂ × ℂ} (hl : 0 < l) (hx : x.2.re ≤ l) (hw : 0 < ‖x.2‖) :
    -V x.1 ‖x.2‖ ≤ gap V l x := by
  obtain ⟨h₁, h₂⟩ := mirror_norm hl hx
  unfold gap
  linarith only [Real.log_le_log hw h₂, h.nonneg x.1 _ (hl.trans_le h₁)]

lemma gap_near {x : ℂ × ℂ} (hl : 0 < l) (hx : x.2.re ≤ l)
    (hw : 0 < ‖x.2‖) (hw' : ‖x.2‖ ≤ 1) :
    2*log l - c ≤ gap V l x := by
  have h₁ := (mirror_norm hl hx).1
  unfold gap
  linarith only [Real.log_le_log hl h₁, h.nonneg x.1 _ (hl.trans_le h₁),
    h.growth x.1 _ hw hw']

/-- The inner boundary disappears by making its radius small enough. -/
lemma compact_bound {x : ℂ × ℂ} {ε : ℝ} (hl : 0 < l) (he : 0 < ε)
    (heta : 0 < η) (hB : 1 ≤ B)
    (hfar : ∀ y : ℂ × ℂ, 0 < ‖y.2‖ → ‖y‖ = B → V y.1 ‖y.2‖ ≤ ε)
    (hx : x.2.re ≤ l) (hw : 0 < ‖x.2‖) (hxb : ‖x‖ ≤ B) :
    -ε - η * log B ≤ barrier V l η x := by
  let δ := min ‖x.2‖ (min 1 (Real.exp ((2*log l - c)/η)))
  have hd : 0 < δ := lt_min hw (lt_min one_pos (Real.exp_pos _))
  have hd1 : δ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd2 : η * log δ ≤ 2*log l - c := by
    rw [mul_comm, ← le_div_iff₀ heta, Real.log_le_iff_le_exp hd]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  apply minimum (cut_compact B l δ) (cut_open B l δ)
    (fun _ hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩)
    (h.barrier_cont hl hd) _ _ x ⟨hxb, hx, min_le_left _ _⟩
  · intro y hy
    exact h.means l η hl heta y ⟨hy.2.1, hd.trans hy.2.2⟩
  · intro y hy no
    obtain ⟨hb, hyl, hyd⟩ := hy
    have hpos := hd.trans_le hyd
    have heq : ‖y‖ = B ∨ y.2.re = l ∨ δ = ‖y.2‖ := by
      by_contra! hn
      exact no ⟨lt_of_le_of_ne hb hn.1, lt_of_le_of_ne hyl hn.2.1, lt_of_le_of_ne hyd hn.2.2⟩
    have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_log hpos ((norm_snd_le y).trans hb)) heta.le
    unfold barrier
    rcases heq with eq | eq | eq
    · linarith only [h.gap_lower hl hyl hpos, hfar y hpos eq, hlog]
    · unfold gap
      rw [mirror_wall eq]
      linarith only [hlog, he]
    · have hn := h.gap_near hl hyl hpos (eq ▸ hd1)
      rw [← eq]
      linarith only [hn, hd2, he, mul_nonneg heta.le (Real.log_nonneg hB)]

/-- Remove both the barrier and the outer boundary. The argument chooses
all three parameters for a putative negative value. -/
theorem gap_nonneg {x : ℂ × ℂ} (hl : 0 < l)
    (hx : x.2.re ≤ l) (hw : 0 < ‖x.2‖) : 0 ≤ gap V l x := by
  by_contra! hg
  let ε := -gap V l x / 3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨T, ht⟩ := h.decay ε he
  let B := max T (max 1 ‖x‖)
  have hb1 : 1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbx : ‖x‖ ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb : ∀ y : ℂ × ℂ, 0 < ‖y.2‖ → ‖y‖ = B → V y.1 ‖y.2‖ ≤ ε := by
    intro y hy ey
    exact ht _ _ hy (show T ≤ ‖y‖ by rw [ey]; exact le_max_left _ _)
  let D := log B - log ‖x.2‖
  have hd : 0 ≤ D := sub_nonneg.mpr (Real.log_le_log hw ((norm_snd_le x).trans hbx))
  let η := ε / (D + 1)
  have hd1 : 0 < D + 1 := by linarith
  have heta : 0 < η := div_pos he hd1
  have ee : η * (D + 1) = ε := div_mul_cancel₀ _ hd1.ne'
  have e := h.compact_bound hl he heta hb1 hb hx hw hbx
  unfold barrier at e
  unfold D at ee
  have hge : gap V l x = -3 * ε := by unfold ε; ring
  linarith only [e, ee, he, heta, hge]

theorem two_radii {r R : ℝ} (a : ℂ) (hr : 0 < r) (hrR : r ≤ R) :
    2*log r + V a r ≤ 2*log R + V a R := by
  have hR := hr.trans_le hrR
  have hl : 0 < (r+R)/2 := by linarith
  have hm : mirror ((r+R)/2) (r : ℂ) = (R : ℂ) := by
    apply Complex.ext
    · change 2*((r+R)/2)-r = R
      ring
    · rfl
  have e := h.gap_nonneg (x := (a, r)) hl
    (show r ≤ (r+R)/2 by linarith) (by simpa using hr.ne')
  simp only [gap, hm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hR] at e
  linarith

end Input

/-- The trace bound in Lemma 4.2 implies the uniform decay input. -/
theorem decay_of_trace {V : ℂ → ℝ → ℝ} {T M : ℝ} (ht : 0 ≤ T) (hm : 0 ≤ M)
    (h : ∀ a r, 0 < r →
      V a r ≤ M / ((max (‖a‖ - T) 0)^2 + r^2)) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, ∀ a r, 0 < r → B ≤ max ‖a‖ r → V a r ≤ ε := by
  let Q := M / ε
  have hq := div_nonneg hm he.le
  refine ⟨T + (Q + 1), ?_⟩
  intro a r hr hb
  refine (h a r hr).trans ((div_le_iff₀ (by positivity)).mpr ?_)
  rw [mul_comm, ← div_le_iff₀ he]
  change Q ≤ _
  have hQ : Q ≤ (Q+1)^2 := by nlinarith [sq_nonneg Q, show 0 ≤ Q from hq]
  rcases le_max_iff.mp hb with ha | ha
  · have ha' : Q + 1 ≤ max (‖a‖ - T) 0 := le_trans (by linarith) (le_max_left _ _)
    exact hQ.trans ((pow_le_pow_left₀ (by unfold Q; positivity) ha' 2).trans
      (le_add_of_nonneg_right (sq_nonneg _)))
  · have ha' : Q + 1 ≤ r := by linarith
    exact hQ.trans ((pow_le_pow_left₀ (by unfold Q; positivity) ha' 2).trans
      (le_add_of_nonneg_left (sq_nonneg _)))

lemma scaled_log {r d : ℝ} (hr : 0 < r) (hd : 0 < d) :
    log (r^2 * d) = 2 * log r + log d := by
  rw [Real.log_mul (by positivity) hd.ne', Real.log_pow]
  norm_num

/-- The two-radii comparison from scalar bounds and a local mean property
for the reflected log determinants. Analytic input: continuity and means. -/
theorem determinant_two_radii {d : ℂ → ℝ → ℝ} {Λ T M : ℝ}
    (ht : 0 ≤ T) (hm : 0 ≤ M)
    (hone : ∀ a r, 0 < r → 1 ≤ d a r)
    (hgrowth : ∀ a r, 0 < r → r ≤ 1 → d a r ≤ 1 + Λ/r^2)
    (htrace : ∀ a r, 0 < r → log (d a r) ≤ M / ((max (‖a‖ - T) 0)^2 + r^2))
    (hc : ContinuousOn (fun y : ℂ × ℝ => d y.1 y.2) {y | 0 < y.2})
    (hmean : ∀ l η, 0 < l → 0 < η →
      MeanPairs (barrier (fun a r => log (d a r)) l η) {x | x.2.re < l ∧ 0 < ‖x.2‖})
    {r R : ℝ} (a : ℂ) (hr : 0 < r) (hrR : r ≤ R) :
    r^2 * d a r ≤ R^2 * d a R := by
  have hd : ∀ a r, 0 < r → 0 < d a r := fun z t h => zero_lt_one.trans_le (hone z t h)
  have hi : Input (fun z t => log (d z t)) (log (1 + Λ)) := by
    refine ⟨fun z t h => Real.log_nonneg (hone z t h), ?_, decay_of_trace ht hm htrace,
      hc.log (fun y hy => (hd _ _ hy).ne'), hmean⟩
    intro z t hp hp'
    rw [add_comm, ← scaled_log hp (hd z t hp)]
    apply Real.log_le_log (mul_pos (by positivity) (hd z t hp))
    refine (mul_le_mul_of_nonneg_left (hgrowth z t hp hp') (sq_nonneg t)).trans ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]
    nlinarith only [hp, hp']
  have hR := hr.trans_le hrR
  have ds := hd a r hr
  have db := hd a R hR
  rw [← Real.log_le_log_iff (by positivity) (by positivity), scaled_log hr ds, scaled_log hR db]
  exact hi.two_radii a hr hrR

end Reflection

namespace Spectrum
open Filter Real

variable {ι : Type*} {μ : ι → ℝ}

lemma finite_one_le (h : ∀ i, 1 ≤ μ i) (s : Finset ι) : 1 ≤ ∏ i ∈ s, μ i := by
  calc
    (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => h i)

/-- A positive convergent Fredholm product dominates each factor, including
on a possibly uncountable index set with extra factors equal to one. -/
theorem eigenvalue_bound {d : ℝ} (h : ∀ i, 1 ≤ μ i) (hp : HasProd μ d) :
    1 ≤ d ∧ ∀ i, μ i ≤ d := by
  classical
  refine ⟨le_hasProd_of_le_prod hp (finite_one_le h), ?_⟩
  intro i
  apply ge_of_tendsto hp
  apply eventually_atTop.mpr
  refine ⟨{i}, fun s hs => ?_⟩
  have hi : i ∈ s := hs (Finset.mem_singleton_self _)
  rw [← Finset.insert_erase hi, Finset.prod_insert (Finset.notMem_erase _ _)]
  exact le_mul_of_one_le_right (zero_le_one.trans (h i)) (finite_one_le h _)

/-- A test-vector version of the relative operator comparison. The weights
are the squared moduli of the coordinates of K_R^(1/2)u in an eigenbasis.
We include the 1-eigenspace, so no completeness assumption is hidden in
either inequality. The spectral expansion itself is an input. -/
theorem relative_form {d m : ℝ} (h : ∀ i, 1 ≤ μ i) (hp : HasProd μ d) (hd : d ≤ m)
    {q Q : ℝ} {weights : ι → ℝ} (hw : ∀ i, 0 ≤ weights i)
    (hlarge : HasSum weights Q) (hsmall : HasSum (fun i => μ i * weights i) q) :
    Q ≤ q ∧ q ≤ m * Q := by
  have hm := (eigenvalue_bound h hp).2
  refine ⟨hasSum_le (fun i => le_mul_of_one_le_left (hw i) (h i)) hlarge hsmall, ?_⟩
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_right ((hm i).trans hd) (hw i))
    hsmall (hlarge.mul_left m)

/-- Last two inequalities of Lemma 4.2. Inputs are the two-radii determinant
bound, the Fredholm product formula for the relative operator, and positivity
of its spectral factors. No logarithmic or quadratic-form bound is assumed. -/
theorem schur_comparison {r R jr jR dr dR : ℝ}
    (hr : 0 < r) (hjr : 0 < jr) (hjR : 0 < jR) (hdr : 0 < dr) (hdR : 0 < dR)
    (htwo : r^2 * dr ≤ R^2 * dR)
    (hμ : ∀ i, 1 ≤ μ i) (hp : HasProd μ ((dr / jr) / (dR / jR))) :
    (0 ≤ (log dr - log jr) - (log dR - log jR) ∧
      (log dr - log jr) - (log dR - log jR) ≤ log ((R^2 * jR) / (r^2 * jr))) ∧
    ∀ {weights : ι → ℝ} {q Q : ℝ}, (∀ i, 0 ≤ weights i) → HasSum weights Q →
      HasSum (fun i => μ i * weights i) q →
      Q ≤ q ∧ q ≤ ((R^2 * jR) / (r^2 * jr)) * Q := by
  have ub : (dr / jr) / (dR / jR) ≤ (R^2 * jR) / (r^2 * jr) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = r^2 * dr := by field_simp
      _ ≤ R^2 * dR := htwo
      _ = _ := by field_simp
  refine ⟨?_, fun hw hw' hq => relative_form hμ hp ub hw hw' hq⟩
  rw [← Real.log_div hdr.ne' hjr.ne', ← Real.log_div hdR.ne' hjR.ne',
      ← Real.log_div (by positivity) (by positivity)]
  exact ⟨Real.log_nonneg (eigenvalue_bound hμ hp).1, Real.log_le_log (by positivity) ub⟩

end Spectrum

namespace Reflection

open Filter MeasureTheory
open scoped Topology

abbrev Point := ℂ × ℂ

/-- The symmetric difference integrates to zero by the local mean value
property. The measure is supported in the unit ball and misses the origin. -/
def difference (f : Point → ℝ) (x : Point) (r : ℝ) (y : Point) :=
  f (x + r • y) + f (x - r • y) - 2 * f x

def MeanAt (σ : Measure Point) (f : Point → ℝ) (x : Point) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (difference f x r) σ ∧
    ∫ y, difference f x r y ∂σ = 0

namespace MeanAt
variable {σ : Measure Point} {f g : Point → ℝ} {x : Point}

lemma sub (hf : MeanAt σ f x) (hg : MeanAt σ g x) :
    MeanAt σ (fun y => f y - g y) x := by
  apply (hf.and hg).mono
  rintro r ⟨⟨if', ef⟩, ig, eg⟩
  have eq : difference (fun y => f y - g y) x r =
      difference f x r - difference g x r := by
    funext y
    simp only [difference, Pi.sub_apply]
    ring
  rw [eq]
  refine ⟨if'.sub ig, ?_⟩
  simp only [Pi.sub_apply, integral_sub if' ig, ef, eg, sub_self]

lemma scale (hf : MeanAt σ f x) (c : ℝ) : MeanAt σ (fun y => c * f y) x := by
  apply hf.mono
  rintro r ⟨ih, eq⟩
  have e : difference (fun y => c * f y) x r = fun y => c * difference f x r y := by
    funext y
    unfold difference
    ring
  rw [e]
  exact ⟨ih.const_mul c, by rw [integral_const_mul, eq, mul_zero]⟩

/-- Extract the one antipodal pair used by the minimum principle. -/
theorem pairs [IsProbabilityMeasure σ] (hs : ∀ᵐ y ∂σ, y ≠ 0 ∧ ‖y‖ ≤ 1)
    {U : Set Point} (h : ∀ x ∈ U, MeanAt σ f x) : MeanPairs f U := by
  classical
  intro x hx V hV hv
  obtain ⟨ε, he, heb⟩ := Metric.isOpen_iff.mp hV x hv
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < ε :=
    Eventually.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)
      (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he))
  obtain ⟨r, ⟨hi, hI⟩, hrp, hre⟩ := ((h x hx).and hr).exists
  have hw : ∃ y : Point, (y ≠ 0 ∧ ‖y‖ ≤ 1) ∧ difference f x r y ≤ 0 := by
    by_contra hn
    have hp : ∀ᵐ y ∂σ, 0 < difference f x r y :=
      hs.mono (fun y hy => lt_of_not_ge (fun heq => hn ⟨y, hy, heq⟩))
    have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ h' => h'.le) hi).mp hI
    obtain ⟨y, hy, heq⟩ := (hp.and hz).exists
    exact hy.ne heq.symm
  obtain ⟨y, ⟨hy, hyb⟩, hm⟩ := hw
  have hsml : ‖r • y‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrp]
    exact (mul_le_of_le_one_right hrp.le hyb).trans_lt hre
  refine ⟨r • y, smul_ne_zero hrp.ne' hy, heb ?_, heb ?_, sub_nonpos.mp hm⟩
  · simpa [Metric.mem_ball, dist_eq_norm] using hsml
  · simpa [Metric.mem_ball, dist_eq_norm] using hsml

end MeanAt

def reflect (l : ℝ) (x : Point) := (x.1, mirror l x.2)

lemma reflect_involution (x : Point) : reflect 0 (reflect 0 x) = x := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Complex.ext
  · change 2*0 - (2*0 - x.2.re) = x.2.re
    ring
  · rfl

def flip : Point ≃ᵐ Point where
  toFun := reflect 0
  invFun := reflect 0
  left_inv := reflect_involution
  right_inv := reflect_involution
  measurable_toFun := (continuous_fst.prodMk ((mirror_continuous 0).comp continuous_snd)).measurable
  measurable_invFun := (continuous_fst.prodMk ((mirror_continuous 0).comp continuous_snd)).measurable

lemma reflect_add (l r : ℝ) (x y : Point) :
    reflect l (x + r • y) = reflect l x + r • flip y := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Complex.ext
  · change 2*l - (x.2 + r • y.2).re = (mirror l x.2 + r • mirror 0 y.2).re
    simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, mirror]
    ring
  · change (x.2 + r • y.2).im = (mirror l x.2 + r • mirror 0 y.2).im
    simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, mirror]

lemma MeanAt.reflected {σ : Measure Point} (hp : MeasurePreserving flip σ σ)
    {f : Point → ℝ} {x : Point} {l : ℝ} (h : MeanAt σ f (reflect l x)) :
    MeanAt σ (f ∘ reflect l) x := by
  apply h.mono
  rintro r ⟨hi, he⟩
  have eq : difference (f ∘ reflect l) x r = difference f (reflect l x) r ∘ flip := by
    funext y
    have hm := reflect_add l (-r) x y
    simp only [neg_smul, ← sub_eq_add_neg] at hm
    simp only [difference, Function.comp_apply, reflect_add, hm]
  rw [eq]
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  exact (hp.integral_comp' (difference f (reflect l x) r)).trans he

/-- Start with local integral mean identities for the two unreflected
functions V and log |w|. Derive all the reflected barrier inequalities
from invariance of the averaging measure under the linear reflection. -/
theorem barrier_means {σ : Measure Point} [IsProbabilityMeasure σ]
    (hs : ∀ᵐ y ∂σ, y ≠ 0 ∧ ‖y‖ ≤ 1) (hp : MeasurePreserving flip σ σ)
    {V : ℂ → ℝ → ℝ}
    (hv : ∀ x : Point, 0 < ‖x.2‖ → MeanAt σ (fun z => V z.1 ‖z.2‖) x)
    (hlog : ∀ x : Point, 0 < ‖x.2‖ → MeanAt σ (fun z => Real.log ‖z.2‖) x)
    (l η : ℝ) (hl : 0 < l) :
    MeanPairs (barrier V l η) {x | x.2.re < l ∧ 0 < ‖x.2‖} := by
  let W := fun x : Point => (-2 : ℝ) * Real.log ‖x.2‖ - V x.1 ‖x.2‖
  have hw : ∀ x : Point, 0 < ‖x.2‖ → MeanAt σ W x :=
    fun x h => ((hlog x h).scale (-2)).sub (hv x h)
  apply MeanAt.pairs hs
  intro x hx
  have hx' : 0 < ‖(reflect l x).2‖ := hl.trans_le (mirror_norm hl hx.1.le).1
  have eq : barrier V l η = fun y : Point => W y - (W ∘ reflect l) y - η * Real.log ‖y.2‖ := by
    funext y
    simp only [barrier, gap, W, Function.comp_apply, reflect]
    ring
  rw [eq]
  exact ((hw x hx.2).sub ((hw (reflect l x) hx').reflected hp)).sub ((hlog x hx.2).scale η)

/-- Reflection lemma with local mean value hypotheses on V and log |w|.
The measure can be a normalized spherical measure. No global maximum,
monotonicity in the radius or two-radii inequality is assumed. -/
theorem two_radii_of_integral_means {σ : Measure Point} [IsProbabilityMeasure σ]
    (hs : ∀ᵐ y ∂σ, y ≠ 0 ∧ ‖y‖ ≤ 1) (hp : MeasurePreserving flip σ σ)
    {d : ℂ → ℝ → ℝ} {Λ T M : ℝ}
    (ht : 0 ≤ T) (hm : 0 ≤ M)
    (hone : ∀ a r, 0 < r → 1 ≤ d a r)
    (hgrowth : ∀ a r, 0 < r → r ≤ 1 → d a r ≤ 1 + Λ/r^2)
    (htrace : ∀ a r, 0 < r →
      Real.log (d a r) ≤ M / ((max (‖a‖ - T) 0)^2 + r^2))
    (hc : ContinuousOn (fun y : ℂ × ℝ => d y.1 y.2) {y | 0 < y.2})
    (hv : ∀ x : Point, 0 < ‖x.2‖ → MeanAt σ (fun z => Real.log (d z.1 ‖z.2‖)) x)
    (hlog : ∀ x : Point, 0 < ‖x.2‖ → MeanAt σ (fun z => Real.log ‖z.2‖) x)
    {r R : ℝ} (a : ℂ) (hr : 0 < r) (hrR : r ≤ R) :
    r^2 * d a r ≤ R^2 * d a R :=
  determinant_two_radii (d := d) (Λ := Λ) (T := T) (M := M) ht hm hone hgrowth htrace hc
    (fun l η hl _ => barrier_means (σ := σ) (V := fun z t => Real.log (d z t)) hs hp hv hlog l η hl) a hr hrR

end Reflection

namespace Pair

open ContinuousLinearMap

/-- Formal trace consequence. The additive functional can be an additive
extension of the trace from the ideal of trace class functions. Its values
are used only on currents, their derivatives, and zero. Jacobi's first
derivative formula and differentiation under the trace are explicit inputs. -/
theorem trace_laplacian (p : Pair R) {da dbar dw dwbar : R →+ R} {w v : R}
    (ha : p.Direction da 1 0 0) (hb : p.Direction dbar 0 1 0)
    (hw : p.Direction dw 0 0 v) (hv : p.Direction dwbar 0 0 w)
    (hvw : v * w = p.s) (hdv : dwbar v = 1)
    (cw : ∀ z, w * z = z * w) (cv : ∀ z, v * z = z * v)
    {S : Type*} [AddCommGroup S] (tr : R →+ S) (V : S) (a b u t : S →+ S)
    (ja : a V = tr (p.L * da p.J)) (jw : u V = tr (p.L * dw p.J))
    (ta : b (tr (p.L * da p.J)) = tr (dbar (p.L * da p.J)))
    (tw : t (tr (p.L * dw p.J)) = tr (dwbar (p.L * dw p.J))) :
    b (a V) + t (u V) = 0 := by
  rw [ja, jw, ta, tw, ← map_add, p.divergence ha hb hw hv hvw hdv cw cv, map_zero]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Evaluate the ring identities at a point in an actual Hilbert space.
Only a factorization J = U*U is required, not a choice of inverse square
root. The expression on the left is j² Δ(log j) / 4 after the scalar
logarithm chain rule. -/
theorem diagonal_nonnegative (p : Pair R) {da dbar dw dwbar : R →+ R} {w v : R}
    (ha : p.Direction da 1 0 0) (hb : p.Direction dbar 0 1 0)
    (hw : p.Direction dw 0 0 v) (hv : p.Direction dwbar 0 0 w)
    (hvw : v * w = p.s) (hdv : dwbar v = 1)
    (cw : ∀ z, w * z = z * w) (cv : ∀ z, v * z = z * v)
    (ev : R →+* (F →L[ℂ] F)) (U : F →L[ℂ] F) (e : F)
    (hu : ev p.J = adjoint U * U)
    (hadj : ev (dbar p.J) = adjoint (ev (da p.J)))
    (hwadj : ev (dwbar p.J) = adjoint (ev (dw p.J))) :
    0 ≤ (⟪e, ev p.J e⟫_ℂ).re * (⟪e, ev (dbar (da p.J) + dwbar (dw p.J)) e⟫_ℂ).re -
        (‖⟪e, ev (da p.J) e⟫_ℂ‖ ^ 2 + ‖⟪e, ev (dw p.J) e⟫_ℂ‖ ^ 2) := by
  have inv (x : F) : adjoint U (U (ev p.L x)) = x := by
    change ((adjoint U * U) * ev p.L) x = x
    rw [← hu, ← map_mul, p.JL, map_one, one_apply_eq_self]
  have pair (x : F) : ⟪e, x⟫_ℂ = ⟪U e, U (ev p.L x)⟫_ℂ := by
    rw [← adjoint_inner_right, inv]
  have sqterm (Q : F →L[ℂ] F) :
      (⟪e, (adjoint Q * ev p.L * Q) e⟫_ℂ).re = ‖U (ev p.L (Q e))‖ ^ 2 := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, adjoint_inner_right,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_left U, inv]
    rfl
  have first : (⟪e, ev p.J e⟫_ℂ).re = ‖U e‖ ^ 2 := by
    rw [hu, mul_apply_eq_comp, adjoint_inner_right, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  rw [first, p.mixed_second ha hb hw hv hvw hdv cw cv, map_add, map_mul, map_mul,
    map_mul, map_mul, hadj, hwadj, show ∀ (A B : F →L[ℂ] F), (A + B) e = A e + B e from fun _ _ => rfl, inner_add_right,
    Complex.add_re, sqterm, sqterm, pair (ev (da p.J) e), pair (ev (dw p.J) e)]
  exact column_inequality _ _ _

end Pair
end
end Hyponormal.Determinant
