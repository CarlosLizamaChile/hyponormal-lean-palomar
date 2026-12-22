module

public import Hyponormal.WaveStep
public import Hyponormal.CosLimit
public import Hyponormal.ScalarLimit

@[expose] public section

open Filter Topology ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace InnerProduct
noncomputable section
namespace Hyponormal.Wave
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable {F : ℂ → (H →L[ℂ] H)} {f : ℂ → ℂ}

open HeatSquare
theorem major_one :
    Major (fun _ => (1:Op)) (fun _ => (1:ℂ)) := by
  refine ⟨continuous_const,continuous_const,fun _ => norm_id_le,fun _ => norm_one.le,?_⟩
  intro τ ht p
  simp_rw [mul_one]
  rw [integral_smul_const, norm_smul, weight_fourier ht p,Complex.ofReal_re,
    Complex.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) norm_id_le

theorem Major.contraction (hm : Major F f) (B : Op) (hb : ‖B‖ ≤ 1) :
    Major (fun z => B * F z) f := by
  refine ⟨(continuous_const (y := B)).mul hm.cont,hm.scalar,
    fun z => (norm_mul_le _ _).trans ((mul_le_mul hb (hm.bound z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)),hm.sbound,?_⟩
  intro τ ht p
  simp_rw [← mul_smul_comm]
  rw [← left_mul_integral _ _ (hm.left ht p)]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans (hm.dom ht p))

private theorem weighted_limit {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] {V : ℕ → ℂ → X} {g : ℂ → X}
    (h : ∀ n, Continuous (V n)) (hb : ∀ n a, ‖V n a‖ ≤ 1)
    (hl : ∀ a, Tendsto (fun n => V n a) atTop (𝓝 (g a))) {τ : ℝ} (ht : 0 < τ) (p : ℂ) :
    Tendsto (fun n => ∫ z, weight τ p z • V n z ∂Gaussian.area)
      atTop (𝓝 (∫ z, weight τ p z • g z ∂Gaussian.area)) := by
  have hw := weight_integrable ht p
  refine tendsto_integral_of_dominated_convergence (fun z => ‖weight τ p z‖)
    (fun n => hw.aestronglyMeasurable.smul (h n).aestronglyMeasurable) hw.norm
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => tendsto_const_nhds.smul (hl z))
  exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hb n z))

theorem major_limit {V : ℕ → ℂ → (H →L[ℂ] H)} {v : ℕ → ℂ → ℂ}
    (hm : ∀ n, Major (V n) (v n)) (hc : Continuous F) (hc' : Continuous f)
    (hl : ∀ z, Tendsto (fun n => V n z) atTop (𝓝 (F z)))
    (hl' : ∀ z, Tendsto (fun n => v n z) atTop (𝓝 (f z))) : Major F f := by
  refine ⟨hc,hc',fun z => le_of_tendsto' (hl z).norm (fun n => (hm n).bound z),
    fun z => le_of_tendsto' (hl' z).norm (fun n => (hm n).sbound z),?_⟩
  intro τ ht p
  have h1 := weighted_limit (fun n => (hm n).cont) (fun n => (hm n).bound) hl ht p
  have h2 := weighted_limit (fun n => (hm n).scalar) (fun n => (hm n).sbound) hl' ht p
  exact le_of_tendsto_of_tendsto' h1.norm (Complex.continuous_re.continuousAt.tendsto.comp h2)
    (fun n => (hm n).dom ht p)

theorem wave_powers (hm : Major F f) (B : Op) (hB : adjoint B = B) (r : ℂ) (t : ℝ) (n : ℕ) :
    Major (fun z => wave (B - (coord r z : ℂ) • 1) t ^ n * F z)
      (fun z => halfSum (coord r z) t ^ n * f z) := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using hm
  | succ n ih =>
    simp_rw [pow_succ', mul_assoc]
    exact wave_step ih B hB r t

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1100000 in
theorem heat_major (hm : Major F f) (B : Op) (hB : adjoint B = B)
    (r : ℂ) (v : ℝ) (hv : 0 < v) :
    Major (fun z => semigroup (B - (coord r z : ℂ) • 1) v * F z)
      (fun z => ((Real.exp (-v * (coord r z)^2) : ℝ) : ℂ) * f z) := by
  have h (z : ℂ) : adjoint (B - (coord r z : ℂ) • (1:Op)) =
      B - (coord r z : ℂ) • (1:Op) := by
    rw [map_sub, hB, map_smulₛₗ, Complex.conj_ofReal,show adjoint (1:Op) = 1 from adjoint_id]
  refine major_limit (fun n => wave_powers hm B hB r (Real.sqrt (2*v / ((n:ℝ)+1))) (n+1))
    ?_ ?_ ?_ ?_
  · have hc : Continuous (fun z => B - (coord r z : ℂ) • (1:Op)) := by unfold coord; fun_prop
    let +nondep : NormedAlgebra ℚ Op := .restrictScalars ℚ ℝ Op
    have he : Continuous (fun z => semigroup (B - (coord r z : ℂ) • (1:Op)) v) :=
      NormedSpace.exp_continuous.comp
        ((continuous_const (y := v)).smul (((adjoint.continuous.comp hc).mul hc).neg))
    exact he.mul hm.cont
  · have he : Continuous (fun z => ((Real.exp (-v * (coord r z)^2) : ℝ) : ℂ)) := by
      unfold coord
      fun_prop
    exact he.mul hm.scalar
  · intro z
    rw [semigroup,h]
    exact (cos_limit _ (h z) v hv).mul tendsto_const_nhds
  · intro z
    exact (scalar_limit _ v hv).mul tendsto_const_nhds
end Hyponormal.Wave
