module

public import Hyponormal.Determinant
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section


noncomputable section
open Filter Topology Set Real
namespace Hyponormal.Determinant.Reflection.PDE

/-!
# The reflection argument from a pointwise differential equation

The hypotheses below involve ordinary univariate derivatives on the four
real coordinate lines. No mean value formula is assumed. We prove a local
pair inequality by a quadratic perturbation and a one-dimensional derivative
test. We then apply it to the reflected logarithmic barrier in Lemma 4.2.
-/

/-- The derivative is defined in a neighbourhood and differentiable at 0. -/
def Second (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) ∧ HasDerivAt g b 0

namespace Second
variable {f g : ℝ → ℝ} {b c : ℝ}

lemma nonneg (h : Second f b) (hm : IsLocalMin f 0) : 0 ≤ b := by
  obtain ⟨p, hp, hb⟩ := h
  have he : p 0 = 0 := hp.self_of_nhds.deriv.symm.trans hm.deriv_eq_zero
  by_contra! hn
  have hn' := hb.tendsto_slope_zero_right.eventually (gt_mem_nhds hn)
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t < 0 := by
    filter_upwards [hn', self_mem_nhdsWithin] with t ht ht'
    simp only [mem_Ioi] at ht'
    simp only [zero_add, he, sub_zero, smul_eq_mul] at ht
    by_contra! h
    exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht'.le) h) ht
  have hh' : ∀ᶠ t in 𝓝[>] (0 : ℝ), p t < 0 ∧ HasDerivAt f (p t) t ∧ f 0 ≤ f t :=
    hh.and ((hp.and (show ∀ᶠ t in 𝓝 0, f 0 ≤ f t from hm)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨d,hd,hall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh'
  obtain ⟨e,he₀,hed⟩ := exists_between (show 0 < d from hd)
  have hder : ∀ t ∈ Icc 0 e, HasDerivAt f (p t) t := by
    rintro t ⟨ht,htee⟩
    rcases ht.eq_or_lt with rfl|ht'
    · exact hp.self_of_nhds
    exact (hall (show t ∈ Ioo 0 d from ⟨ht',htee.trans_lt hed⟩)).2.1
  obtain ⟨z,hz,hze⟩ := exists_hasDerivAt_eq_slope f p he₀
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  have hneg := (hall (show z ∈ Ioo 0 d from ⟨hz.1,hz.2.trans hed⟩)).1
  have hle := (hall (show e ∈ Ioo 0 d from ⟨he₀,hed⟩)).2.2
  rw [hze] at hneg
  exact not_lt_of_ge (div_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr he₀.le)) hneg

lemma const (a : ℝ) : Second (fun _ => a) 0 :=
  ⟨fun _ => 0, Eventually.of_forall (fun _ => hasDerivAt_const _ _), hasDerivAt_const _ _⟩

lemma add (hf : Second f b) (hg : Second g c) : Second (fun t => f t + g t) (b+c) := by
  obtain ⟨p,hp,hb⟩ := hf
  obtain ⟨q,hq,hc⟩ := hg
  exact ⟨fun t => p t + q t, (hp.and hq).mono fun _ h => h.1.add h.2, hb.add hc⟩

lemma sub (hf : Second f b) (hg : Second g c) : Second (fun t => f t - g t) (b-c) := by
  obtain ⟨p,hp,hb⟩ := hf
  obtain ⟨q,hq,hc⟩ := hg
  exact ⟨fun t => p t - q t, (hp.and hq).mono fun _ h => h.1.sub h.2, hb.sub hc⟩

lemma scale (a : ℝ) (hf : Second f b) : Second (fun t => a * f t) (a * b) := by
  obtain ⟨p,hp,hb⟩ := hf
  exact ⟨fun t => a * p t, hp.mono fun _ h => h.const_mul a, hb.const_mul a⟩

lemma reflect (hf : Second f b) : Second (fun t => f (-t)) b := by
  obtain ⟨p,hp,hb⟩ := hf
  have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
  refine ⟨fun t => -p (-t), ?_, ?_⟩
  · filter_upwards [ht.eventually hp] with t ht'
    simpa [Function.comp_def] using ht'.comp t (hasDerivAt_id' t).neg
  · have hb' : HasDerivAt p b (-(0:ℝ)) := by simpa
    simpa [Function.comp_def] using! (hb'.comp 0 (hasDerivAt_id' (0:ℝ)).neg).neg

end Second

abbrev P := ℂ × ℂ
def line (x e : P) (t : ℝ) := x + t • e
def A : P := (1,0)
def B : P := (Complex.I,0)
def C : P := (0,1)
def D : P := (0,Complex.I)

/-- The Laplacian on the two complex coordinates, using only the four
pure second derivatives and no mixed regularity hypothesis. -/
def LaplacianAt (f : P → ℝ) (x : P) (L : ℝ) : Prop :=
  ∃ a b c d, Second (f ∘ line x A) a ∧ Second (f ∘ line x B) b ∧
    Second (f ∘ line x C) c ∧ Second (f ∘ line x D) d ∧ a + b + c + d = L

abbrev HarmonicAt (f : P → ℝ) (x : P) : Prop := LaplacianAt f x 0

namespace LaplacianAt
variable {f g : P → ℝ} {x : P} {L M : ℝ}

lemma add (hf : LaplacianAt f x L) (hg : LaplacianAt g x M) :
    LaplacianAt (fun y => f y + g y) x (L+M) := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,rfl⟩ := hf
  obtain ⟨u,v,w,z,k₁,k₂,k₃,k₄,rfl⟩ := hg
  exact ⟨_,_,_,_, h₁.add k₁, h₂.add k₂, h₃.add k₃, h₄.add k₄, by ring⟩

lemma sub (hf : LaplacianAt f x L) (hg : LaplacianAt g x M) :
    LaplacianAt (fun y => f y - g y) x (L-M) := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,rfl⟩ := hf
  obtain ⟨u,v,w,z,k₁,k₂,k₃,k₄,rfl⟩ := hg
  exact ⟨_,_,_,_, h₁.sub k₁, h₂.sub k₂, h₃.sub k₃, h₄.sub k₄, by ring⟩

lemma scale (k : ℝ) (hf : LaplacianAt f x L) :
    LaplacianAt (fun y => k * f y) x (k * L) := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,rfl⟩ := hf
  exact ⟨_,_,_,_, h₁.scale k, h₂.scale k, h₃.scale k, h₄.scale k, by ring⟩

lemma nonneg (h : LaplacianAt f x L) (hm : IsLocalMin f x) : 0 ≤ L := by
  have step (e : P) : IsLocalMin (f ∘ line x e) 0 := by
    have h' : IsLocalMin f (line x e 0) := by simpa [line] using hm
    exact h'.comp_continuous ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt)
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,rfl⟩ := h
  exact add_nonneg (add_nonneg (add_nonneg (h₁.nonneg (step _)) (h₂.nonneg (step _)))
    (h₃.nonneg (step _))) (h₄.nonneg (step _))
end LaplacianAt

lemma quad_deriv (x c t : ℝ) :
    HasDerivAt (fun u => (x+u)^2+c) (2*(x+t)) t := by
  simpa using (((hasDerivAt_id' t).const_add x).pow 2).add_const c

lemma quad_second (x c : ℝ) : Second (fun t => (x+t)^2+c) 2 := by
  refine ⟨fun t => 2*(x+t), Eventually.of_forall (quad_deriv x c), ?_⟩
  simpa using ((hasDerivAt_id' (0:ℝ)).const_add x).const_mul 2

lemma square_laplacian (x : P) : LaplacianAt square x 8 := by
  refine ⟨2,2,2,2,?_,?_,?_,?_,by norm_num⟩
  · convert quad_second x.1.re (x.1.im^2 + ‖x.2‖^2) using 1
    funext t
    simp [line,A,square,Complex.sq_norm,Complex.normSq_apply]
    ring
  · convert quad_second x.1.im (x.1.re^2 + ‖x.2‖^2) using 1
    funext t
    simp [line,B,square,Complex.sq_norm,Complex.normSq_apply]
    ring
  · convert quad_second x.2.re (x.2.im^2 + ‖x.1‖^2) using 1
    funext t
    simp [line,C,square,Complex.sq_norm,Complex.normSq_apply]
    ring
  · convert quad_second x.2.im (x.2.re^2 + ‖x.1‖^2) using 1
    funext t
    simp [line,D,square,Complex.sq_norm,Complex.normSq_apply]
    ring

lemma log_quad_second (x c : ℝ) (h : x^2+c ≠ 0) :
    Second (fun t => log ((x+t)^2+c)) ((2*(x^2+c)-4*x^2)/(x^2+c)^2) := by
  refine ⟨fun t => (2*(x+t))/((x+t)^2+c), ?_, ?_⟩
  · have ht := (quad_deriv x c 0).continuousAt.eventually_ne (y := 0) (by simpa)
    filter_upwards [ht] with t ht'
    exact (quad_deriv x c t).log ht'
  · have hp := ((hasDerivAt_id' (0:ℝ)).const_add x).const_mul 2
    convert hp.div (quad_deriv x c 0) (by simpa) using 1
    ring

lemma log_norm_eq (w : ℂ) : log ‖w‖ = (1/2:ℝ)*log (w.re^2+w.im^2) := by
  have he : w.re^2+w.im^2 = ‖w‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  rw [he, Real.log_pow]
  norm_num
  ring

lemma log_harmonic {x : P} (hx : 0 < ‖x.2‖) :
    HarmonicAt (fun y => log ‖y.2‖) x := by
  let r := x.2.re
  let s := x.2.im
  have h : r^2+s^2 ≠ 0 := by
    have he : r^2+s^2 = ‖x.2‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
    exact he.symm ▸ (sq_pos_of_pos hx).ne'
  have hr := (log_quad_second r (s^2) h).scale (1/2:ℝ)
  have hs := (log_quad_second s (r^2) (by rwa [add_comm])).scale (1/2:ℝ)
  refine ⟨0,0, (1/2:ℝ)*((2*(r^2+s^2)-4*r^2)/(r^2+s^2)^2),
    (1/2:ℝ)*((2*(s^2+r^2)-4*s^2)/(s^2+r^2)^2),?_,?_,?_,?_,?_⟩
  · simpa [Function.comp_def,line,A] using Second.const (log ‖x.2‖)
  · simpa [Function.comp_def,line,B] using Second.const (log ‖x.2‖)
  · convert hr using 1
    funext t
    simp [line,C,log_norm_eq,r,s]
  · convert hs using 1
    funext t
    simp [line,D,log_norm_eq,r,s,add_comm (x.2.re^2)]
  · rw [add_comm (s^2) (r^2)]
    ring

/-- Classical minimum principle by subtracting a small positive multiple of
the Euclidean square norm. No positivity or convexity of the domain is needed. -/
theorem minimum {f : P → ℝ} {K U : Set P} {c : ℝ}
    (hk : IsCompact K) (hu : IsOpen U) (hsub : U ⊆ K) (hc : ContinuousOn f K)
    (hf : ∀ x ∈ U, ∃ L ≤ 0, LaplacianAt f x L)
    (hb : ∀ x ∈ K, x ∉ U → c ≤ f x) (z : P) (hz : z ∈ K) : c ≤ f z := by
  by_contra! hz'
  obtain ⟨m,_,hm⟩ := hk.exists_isMaxOn ⟨z,hz⟩ square_continuous.continuousOn
  let ε := (c - f z)/(square m + 1)
  have hq (x : P) : 0 ≤ square x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpos : 0 < square m + 1 := by linarith [hq m]
  have he : 0 < ε := div_pos (sub_pos.mpr hz') hpos
  have heq : ε * (square m + 1) = c - f z := div_mul_cancel₀ _ hpos.ne'
  let g : P → ℝ := fun y => f y - ε * square y
  have cg : ContinuousOn g K := hc.sub (continuousOn_const.mul square_continuous.continuousOn)
  obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn ⟨z,hz⟩ cg
  have hyu : y ∉ U := by
    intro h
    obtain ⟨L,hL,hf'⟩ := hf y h
    have hl : 0 ≤ L - ε * 8 :=
      (hf'.sub ((square_laplacian y).scale ε)).nonneg
        (hmin.isLocalMin (mem_of_superset (hu.mem_nhds h) hsub))
    linarith
  have hg : f y - ε * square y ≤ f z - ε * square z := hmin hz
  linarith only [he,heq,hg,hb y hy hyu,mul_nonneg he.le (hq z),mul_le_mul_of_nonneg_left (hm hy) he.le]

lemma add_shift {f : P → ℝ} {x y : P} {L : ℝ} (h : LaplacianAt f (x+y) L) :
    LaplacianAt (fun u => f (x+u)) y L := by
  simpa only [LaplacianAt, Function.comp_def, line, add_assoc] using h

lemma sub_shift {f : P → ℝ} {x y : P} {L : ℝ} (h : LaplacianAt f (x-y) L) :
    LaplacianAt (fun u => f (x-u)) y L := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,he⟩ := h
  refine ⟨a,b,c,d,?_,?_,?_,?_,he⟩
  all_goals
    simp only [Function.comp_def,line,sub_add_eq_sub_sub]
  · simpa only [Function.comp_def,line,neg_smul,← sub_eq_add_neg] using h₁.reflect
  · simpa only [Function.comp_def,line,neg_smul,← sub_eq_add_neg] using h₂.reflect
  · simpa only [Function.comp_def,line,neg_smul,← sub_eq_add_neg] using h₃.reflect
  · simpa only [Function.comp_def,line,neg_smul,← sub_eq_add_neg] using h₄.reflect

open Metric

/-- In particular the old pair hypothesis follows from a differential
inequality. Minimize the sum of the two translates on a sphere and
compare the minimum with the value at its centre. -/
theorem meanPairs_of_laplacian {f : P → ℝ} {U : Set P} (hu : IsOpen U)
    (hc : ContinuousOn f U) (hf : ∀ x ∈ U, ∃ L ≤ 0, LaplacianAt f x L) :
    MeanPairs f U := by
  intro x hx V hv hxv
  have hw := (hu.inter hv).mem_nhds (show x ∈ U ∩ V from ⟨hx,hxv⟩)
  have hp : (fun y : P => x + y) ⁻¹' (U ∩ V) ∈ 𝓝 0 :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hw)
  have hn : (fun y : P => x - y) ⁻¹' (U ∩ V) ∈ 𝓝 0 :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hw)
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hp hn)
  let g : P → ℝ := fun y => f (x+y) + f (x-y)
  have hg : ContinuousOn g (closedBall 0 r) :=
    (hc.comp (continuous_const.add continuous_id).continuousOn (fun _ h => (hsub h).1.1)).add
      (hc.comp (continuous_const.sub continuous_id).continuousOn (fun _ h => (hsub h).2.1))
  obtain ⟨y,hy,hmin⟩ := (isCompact_sphere (0:P) r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hg.mono sphere_subset_closedBall)
  have h0 : g y ≤ g 0 := by
    refine minimum (isCompact_closedBall (0:P) r) isOpen_ball ball_subset_closedBall hg
      ?_ ?_ 0 (mem_closedBall_self hr.le)
    · intro u hu'
      have hpm := hsub (ball_subset_closedBall hu')
      obtain ⟨a,ha,hA⟩ := hf _ hpm.1.1
      obtain ⟨b,hb,hB⟩ := hf _ hpm.2.1
      exact ⟨a+b,add_nonpos ha hb,(add_shift hA).add (sub_shift hB)⟩
    · intro u huc hub
      exact hmin (mem_sphere.mpr (le_antisymm (mem_closedBall.mp huc)
        (not_lt.mp (mt mem_ball.mpr hub))))
  have hpm := hsub (sphere_subset_closedBall hy)
  have hyne : y ≠ 0 := fun h => by
    have h' := mem_sphere.mp hy
    rw [h,dist_self] at h'
    exact hr.ne h'
  exact ⟨y,hyne,hpm.1.2,hpm.2.2,by simpa [g,two_mul] using h0⟩

/-- An affine reflection reverses exactly one of the four coordinates. -/
def reflected (l : ℝ) (x : P) : P := (x.1, mirror l x.2)

lemma refl_A (l : ℝ) (x : P) (t : ℝ) :
    reflected l (line x A t) = line (reflected l x) A t := by
  simp [reflected,line,A]

lemma refl_B (l : ℝ) (x : P) (t : ℝ) :
    reflected l (line x B t) = line (reflected l x) B t := by
  simp [reflected,line,B]

lemma refl_C (l : ℝ) (x : P) (t : ℝ) :
    reflected l (line x C t) = line (reflected l x) C (-t) := by
  apply Prod.ext
  · simp [reflected,line,C]
  apply Complex.ext
  · simp [reflected,line,C,mirror]; ring
  · simp [reflected,line,C,mirror]

lemma refl_D (l : ℝ) (x : P) (t : ℝ) :
    reflected l (line x D t) = line (reflected l x) D t := by
  apply Prod.ext
  · simp [reflected,line,D]
  apply Complex.ext
  · simp [reflected,line,D,mirror]
  · simp [reflected,line,D,mirror]

lemma reflected_laplacian {f : P → ℝ} {l L : ℝ} {x : P}
    (h : LaplacianAt f (reflected l x) L) :
    LaplacianAt (f ∘ reflected l) x L := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,he⟩ := h
  refine ⟨a,b,c,d,?_,?_,?_,?_,he⟩
  · simpa only [Function.comp_def,refl_A] using h₁
  · simpa only [Function.comp_def,refl_B] using h₂
  · simpa only [Function.comp_def,refl_C] using h₃.reflect
  · simpa only [Function.comp_def,refl_D] using h₄

lemma barrier_harmonic {V : ℂ → ℝ → ℝ} {l : ℝ} (hl : 0 < l) (η : ℝ)
    (hf : ∀ y : P, 0 < ‖y.2‖ → HarmonicAt (fun z => V z.1 ‖z.2‖) y)
    (x : P) (hx : x.2.re < l ∧ 0 < ‖x.2‖) :
    HarmonicAt (barrier V l η) x := by
  have hr : 0 < ‖(reflected l x).2‖ := hl.trans_le (mirror_norm hl hx.1.le).1
  have h := ((((reflected_laplacian (log_harmonic hr)).scale 2).sub
    ((log_harmonic hx.2).scale 2)).sub (hf x hx.2)).add (reflected_laplacian (hf _ hr))
  have he := h.sub ((log_harmonic hx.2).scale η)
  rw [mul_zero,mul_zero,sub_zero,sub_zero,add_zero,sub_zero] at he
  exact he

lemma barrier_means_of_pde {V : ℂ → ℝ → ℝ}
    (hc : ContinuousOn (fun y : ℂ × ℝ => V y.1 y.2) {y | 0 < y.2})
    (hf : ∀ x : P, 0 < ‖x.2‖ → HarmonicAt (fun z => V z.1 ‖z.2‖) x)
    (l η : ℝ) (hl : 0 < l) :
    MeanPairs (barrier V l η) {x | x.2.re < l ∧ 0 < ‖x.2‖} := by
  let U : Set P := {x | x.2.re < l ∧ 0 < ‖x.2‖}
  have hu : IsOpen U :=
    (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd.norm)
  apply meanPairs_of_laplacian hu
  · have hw : ∀ x ∈ U, 0 < ‖x.2‖ := fun _ hx => hx.2
    have hw' : ∀ x ∈ U, 0 < ‖mirror l x.2‖ :=
      fun _ hx => hl.trans_le (mirror_norm hl hx.1.le).1
    have mw : Continuous (fun x : P => ‖mirror l x.2‖) :=
      ((mirror_continuous l).comp continuous_snd).norm
    have lw := continuous_snd.norm.continuousOn.log (fun x hx => (hw x hx).ne')
    have lw' := mw.continuousOn.log (fun x hx => (hw' x hx).ne')
    have vw := hc.comp (continuous_fst.prodMk continuous_snd.norm).continuousOn
      (show Set.MapsTo (fun x : P => (x.1, ‖x.2‖)) U {y | 0 < y.2} from hw)
    have vw' := hc.comp (continuous_fst.prodMk mw).continuousOn
      (show Set.MapsTo (fun x : P => (x.1, ‖mirror l x.2‖)) U {y | 0 < y.2} from hw')
    exact ((((continuousOn_const.mul lw').sub (continuousOn_const.mul lw)).sub vw).add vw').sub
      (continuousOn_const.mul lw)
  · intro x hx
    exact ⟨0,le_rfl,barrier_harmonic hl η hf x hx⟩

/-- Lemma 4.2, first inequality. The analytic hypothesis is the differential
equation on the original log determinant alone. Reflection, the barrier,
the compact minimum principle and all truncation limits are proved here
and in Determinant.Reflection. -/
theorem determinant_two_radii {d : ℂ → ℝ → ℝ} {Λ T M : ℝ}
    (ht : 0 ≤ T) (hm : 0 ≤ M)
    (hone : ∀ a r, 0 < r → 1 ≤ d a r)
    (hgrowth : ∀ a r, 0 < r → r ≤ 1 → d a r ≤ 1 + Λ/r^2)
    (htrace : ∀ a r, 0 < r → log (d a r) ≤ M / ((max (‖a‖ - T) 0)^2 + r^2))
    (hc : ContinuousOn (fun y : ℂ × ℝ => d y.1 y.2) {y | 0 < y.2})
    (hpde : ∀ x : P, 0 < ‖x.2‖ → HarmonicAt (fun z => log (d z.1 ‖z.2‖)) x)
    {r R : ℝ} (a : ℂ) (hr : 0 < r) (hrR : r ≤ R) :
    r^2 * d a r ≤ R^2 * d a R := by
  refine Reflection.determinant_two_radii ht hm hone hgrowth htrace hc ?_ a hr hrR
  have hd : ∀ a r, 0 < r → 0 < d a r := fun z t h => zero_lt_one.trans_le (hone z t h)
  exact fun l η hl _ => barrier_means_of_pde (V := fun a r => log (d a r))
    (hc.log (fun y hy => (hd _ _ hy).ne')) hpde l η hl

/-- Input for the scalar logarithm rule on a coordinate slice. -/
structure Jet (f : ℝ → ℝ) (a b : ℝ) : Prop where
  first : HasDerivAt f a 0
  near : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t
  second : HasDerivAt (deriv f) b 0

lemma Jet.log {f : ℝ → ℝ} {a b : ℝ} (hf : Jet f a b) (h : f 0 ≠ 0) :
    Second (fun t => Real.log (f t)) ((b * f 0 - a^2)/(f 0)^2) := by
  refine ⟨fun t => deriv f t / f t, ?_, ?_⟩
  · filter_upwards [hf.near, hf.first.continuousAt.eventually_ne h] with t ht ht'
    exact ht.hasDerivAt.log ht'
  · simpa [hf.first.deriv,sq] using! hf.second.div hf.first h

lemma Jet.log_line {f : P → ℝ} {x e : P} {a b : ℝ} (hf : Jet (f ∘ line x e) a b)
    (hx : f x ≠ 0) :
    Second ((Real.log ∘ f) ∘ line x e) ((b*f x-a^2)/(f x)^2) := by
  have he : (f ∘ line x e) 0 = f x := by simp [line]
  have h := hf.log (he.symm ▸ hx)
  rw [he] at h
  exact h

lemma line_deriv (x e : P) (t : ℝ) : HasDerivAt (line x e) e t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const e).const_add x

/-- A twice Fréchet differentiable function has a jet on each line. -/
lemma jet_of_fderiv {f : P → ℝ} {x : P}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    {B : P →L[ℝ] P →L[ℝ] ℝ} (hb : HasFDerivAt (fderiv ℝ f) B x) (e : P) :
    Jet (f ∘ line x e) (fderiv ℝ f x e) (B e e) := by
  have he : line x e 0 = x := by simp [line]
  have he' : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (f ∘ line x e) (fderiv ℝ f (line x e t) e) t := by
    have ht : Tendsto (line x e) (𝓝 0) (𝓝 x) := by
      simpa only [ContinuousAt, he] using (line_deriv x e 0).continuousAt
    filter_upwards [ht.eventually h] with t hh
    exact hh.hasFDerivAt.comp_hasDerivAt t (line_deriv x e t)
  refine ⟨by simpa only [he] using he'.self_of_nhds,
    he'.mono fun _ h' => h'.differentiableAt, ?_⟩
  have hb' : HasFDerivAt (fderiv ℝ f) B (line x e 0) := he.symm ▸ hb
  have h₁ := (hb'.comp_hasDerivAt 0 (line_deriv x e 0)).clm_apply (hasDerivAt_const (0:ℝ) e)
  have h₂ : deriv (f ∘ line x e) =ᶠ[𝓝 0] fun t => fderiv ℝ f (line x e t) e :=
    he'.mono fun _ hh => hh.deriv
  apply HasDerivAt.congr_of_eventuallyEq _ h₂
  simpa only [map_zero,add_zero,Function.comp_def] using h₁

theorem laplacian_of_fderiv {f : P → ℝ} {x : P}
    (h : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    {H : P →L[ℝ] P →L[ℝ] ℝ} (hb : HasFDerivAt (fderiv ℝ f) H x) :
    LaplacianAt f x (H A A + H B B + H C C + H D D) := by
  have hsec (e : P) : Second (f ∘ line x e) (H e e) := by
    have hj := jet_of_fderiv h hb e
    exact ⟨_,hj.near.mono (fun _ ht => ht.hasDerivAt),hj.second⟩
  exact ⟨_,_,_,_,hsec A,hsec B,hsec C,hsec D,rfl⟩

theorem laplacian_log {f : P → ℝ} {x : P} {a b c d a' b' c' d' : ℝ}
    (hx : f x ≠ 0) (ha : Jet (f ∘ line x A) a a') (hb : Jet (f ∘ line x B) b b')
    (hc : Jet (f ∘ line x C) c c') (hd : Jet (f ∘ line x D) d d') :
    LaplacianAt (Real.log ∘ f) x
      (((a'+b'+c'+d')*f x-(a^2+b^2+c^2+d^2))/(f x)^2) := by
  exact ⟨_,_,_,_,ha.log_line hx,hb.log_line hx,hc.log_line hx,hd.log_line hx,by ring⟩

end Hyponormal.Determinant.Reflection.PDE
