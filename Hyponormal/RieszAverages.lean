module

public import Hyponormal.Potential
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section


/-! §5: comparison of the pointwise Riesz formula with actual four-dimensional
ball averages. All integrability conditions for Fubini are proved below. -/

noncomputable section
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
namespace Hyponormal.Potential

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν μ : Measure X} {V : ℝ}

/-- The inverse square has a genuine integral on every ball. We use the
uniform estimate on bounded level sets, so that no conclusion depends
on the default value of a divergent Bochner integral. -/
theorem inverse_square_integrable
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)
    (z x : X) {R : ℝ} (hR : 0 < R) :
    Integrable (fun y => 1 / dist y x ^ 2) (ν.restrict (closedBall z R)) := by
  let B := closedBall z R
  let f : X → ℝ := fun y => 1 / dist y x ^ 2
  let s (n : ℕ) := {y | f y ≤ (n : ℝ)}
  have hmeas : Measurable f := by unfold f; fun_prop
  have hn (y : X) : 0 ≤ f y := by unfold f; positivity
  have hB := (hvol z R hR).1
  have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr hB.ne
  have hs : AECover (ν.restrict B) atTop s := by
    refine ⟨Eventually.of_forall (fun y => ?_), fun n => measurableSet_le hmeas measurable_const⟩
    obtain ⟨n,hn'⟩ := exists_nat_gt (f y)
    exact (eventually_ge_atTop n).mono (fun m hm => hn'.le.trans (Nat.cast_le.mpr hm))
  apply hs.integrable_of_integral_bounded_of_nonneg_ae (2*V*R^2) _
    (Eventually.of_forall hn)
  · filter_upwards with n
    rw [Measure.restrict_restrict (hs.measurableSet n)]
    exact translated_ball_integral hR (lt_of_le_of_lt (measure_mono inter_subset_right) hB)
      ((measureReal_mono inter_subset_right hB.ne).trans (hvol z R hR).2.le)
      (fun t ht => ⟨(hvol x t ht).1,(hvol x t ht).2.le⟩)
  · intro n
    refine (integrable_const (μ := (ν.restrict B).restrict (s n)) (n:ℝ)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hs.measurableSet n)] with y hy
    rw [Real.norm_of_nonneg (hn y)]
    exact hy

variable [SecondCountableTopology X] [IsFiniteMeasure μ]

theorem inverse_square_prod
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)
    (z : X) {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : X × X => 1 / dist p.1 p.2 ^ 2)
      ((ν.restrict (closedBall z R)).prod μ) := by
  have : IsFiniteMeasure (ν.restrict (closedBall z R)) :=
    isFiniteMeasure_restrict.mpr (hvol z R hR).1.ne
  have hmf : Measurable (fun p : X × X => 1 / dist p.1 p.2 ^ 2) := by fun_prop
  refine (integrable_prod_iff' hmf.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall (fun x => inverse_square_integrable hvol z x hR), ?_⟩
  refine (integrable_const (2 * V * R^2)).mono'
    hmf.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  have eq (y : X) : ‖1 / dist y x ^ 2‖ = 1 / dist y x ^ 2 := Real.norm_of_nonneg (by positivity)
  simp_rw [eq]
  exact translated_ball_integral hR (hvol z R hR).1 (hvol z R hR).2.le
    (fun t ht => ⟨(hvol x t ht).1,(hvol x t ht).2.le⟩)


/-- An averaged potential tested against a constant. -/
theorem compare_potential
    (hV : 0 < V)
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)
    {z : X} {R c ε : ℝ} (hR : 0 < R)
    (hb : ∀ᵐ y ∂ν.restrict (closedBall z R), |c - ∫ x, 1 / dist y x ^ 2 ∂μ| ≤ ε) :
    |c - ∫ x, ballKernel ν z R x ∂μ| ≤ ε := by
  let B := closedBall z R
  let P (y : X) := ∫ x, 1 / dist y x ^ 2 ∂μ
  have : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr (hvol z R hR).1.ne
  have hi := inverse_square_prod (μ := μ) hvol z hR
  have hp : Integrable P (ν.restrict B) := hi.integral_prod_left
  have hm : 0 < ν.real B := (hvol z R hR).2.symm ▸ mul_pos hV (pow_pos hR 4)
  have he : (∫ x, ballKernel ν z R x ∂μ) = (∫ y, P y ∂ν.restrict B) / ν.real B := by
    unfold ballKernel P
    rw [integral_div, integral_integral_swap (f := fun y x => 1 / dist y x ^ 2) hi]
  have hid : c - ∫ x, ballKernel ν z R x ∂μ =
      (∫ y, c - P y ∂ν.restrict B) / ν.real B := by
    rw [he, integral_sub (integrable_const _) hp, integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul, sub_div, mul_div_cancel_left₀ _ hm.ne']
  rw [hid, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  refine abs_integral_le_integral_abs.trans ?_
  have hbound := integral_mono_ae ((integrable_const c).sub hp).abs (integrable_const ε) hb
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at hbound
  exact hbound

/-- From an a.e. Riesz identity on a larger compact set to uniform
approximation on small balls. No harmonic mean values are assumed. -/
theorem average_of_riesz
    (hV : 0 < V)
    (hvol : ∀ z : X, ∀ t : ℝ, 0 < t →
      ν (closedBall z t) < ∞ ∧ ν.real (closedBall z t) = V * t^4)
    {Ω K : Set X} (hK : IsCompact K)
    (hin : ∀ a ∈ Ω, closedBall a 1 ⊆ K)
    {z : X → ℝ → X} (hz : ∀ a ∈ Ω, ∀ r : ℝ, 0 < r → dist (z a r) a ≤ r)
    {U h : X → ℝ} (hc : ContinuousOn h K)
    (hrep : ∀ᵐ y ∂ν.restrict K, U y = h y + ∫ x, 1 / dist y x ^ 2 ∂μ)
    (hosc : ∀ a ∈ Ω, ∀ r : ℝ, 0 < r → ∀ κ : ℝ, 0 < κ → κ < 1/2 →
      ∀ y ∈ closedBall (z a r) (κ*r), |U y - U (z a r)| ≤ -4 * Real.log (1-κ))
    (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1/2) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ Ω,
      |U (z a r) - (h a + ∫ x, ballKernel ν (z a r) (κ*r) x ∂μ)| ≤
        -4 * Real.log (1-κ) + η := by
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc) η hη
  filter_upwards [self_mem_nhdsWithin, Iio_mem_nhds (show (0:ℝ) < δ/2 by positivity)
      |> mem_nhdsWithin_of_mem_nhds, Iio_mem_nhds (show (0:ℝ) < 1/2 by norm_num)
      |> mem_nhdsWithin_of_mem_nhds] with r hr hrδ hr1
  change 0 < r at hr
  change r < δ / 2 at hrδ
  change r < 1 / 2 at hr1
  intro a ha
  have haK := hin a ha (mem_closedBall_self zero_le_one)
  have hclose (y : X) (hy : y ∈ closedBall (z a r) (κ*r)) : dist y a ≤ 2*r :=
    (dist_triangle y (z a r) a).trans ((add_le_add (mem_closedBall.mp hy)
      (hz a ha r hr)).trans (by nlinarith))
  have hsub : closedBall (z a r) (κ*r) ⊆ K := fun y hy =>
    hin a ha (mem_closedBall.mpr ((hclose y hy).trans (by linarith)))
  rw [← sub_sub]
  refine compare_potential hV hvol (mul_pos hk hr) ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet,
    ae_mono (Measure.restrict_mono hsub le_rfl) hrep] with y hy he
  have hd := hmod y (hsub hy) a haK ((hclose y hy).trans_lt (by linarith))
  rw [Real.dist_eq] at hd
  have hu := hosc a ha r hr κ hk hk' y hy
  rw [abs_le] at hu
  rw [abs_lt] at hd
  rw [abs_le]
  constructor <;> linarith only [hu.1, hu.2, hd.1, hd.2, he]

end Hyponormal.Potential
