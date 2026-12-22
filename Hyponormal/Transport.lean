module

public import Hyponormal.LocalFormula
public import Hyponormal.AcrossPlane
public import Hyponormal.RegularKernel
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Hyponormal.Riesz
open Plane
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! # Transporting the local Riesz decomposition to the Euclidean metric

The two coordinate models use different product norms. The Euclidean
ball is contained in the ball for the maximum metric. The Newton
denominator is exactly the squared Euclidean distance. The exceptional
plane is a proper real vector subspace in this second model, so has zero
four-dimensional volume. The finite Riesz measure is transported by
pushforward and divided by the normalization constant.
-/

abbrev euclidCoords : X ≃L[ℝ] P := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ

lemma coords_dist (x : X) (y : P) :
    dist x (euclidCoords.symm y) ^ 2 = q (euclidCoords x) y := by
  rw [Plane.dist_sq]
  rfl

lemma coords_ball (q₀ : ℂ) (r : ℝ) :
    MapsTo euclidCoords (closedBall (axis q₀) r) (closedBall ((q₀,0) : P) r) := by
  intro x hx
  rw [mem_closedBall] at hx ⊢
  refine le_trans ?_ hx
  apply le_of_sq_le_sq _ dist_nonneg
  rw [Plane.dist_sq]
  exact dist_sq_le_q (euclidCoords x) (q₀,0)

lemma euclid_ae_off : ∀ᵐ x : X, (euclidCoords x).2 ≠ 0 := by
  let L : X →ₗ[ℝ] ℂ := (LinearMap.snd ℝ ℂ ℂ).comp euclidCoords.toLinearEquiv.toLinearMap
  have h : LinearMap.ker L ≠ ⊤ := by
    intro he
    have hz : pt 0 1 ∈ LinearMap.ker L := by rw [he]; exact Submodule.mem_top
    exact one_ne_zero (show (1 : ℂ) = 0 from LinearMap.mem_ker.mp hz)
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume (LinearMap.ker L) h)
  intro x hx
  exact LinearMap.mem_ker.mpr (not_not.mp hx)

def normalized (μ : Measure P) (C : ℝ) : Measure X :=
  ENNReal.ofReal C⁻¹ • μ.map euclidCoords.symm

instance normalized_finite (μ : Measure P) [IsFiniteMeasure μ] (C : ℝ) :
    IsFiniteMeasure (normalized μ C) := by
  constructor
  rw [normalized,smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma integral_normalized (μ : Measure P) {C : ℝ} (hc : 0 < C) (x : X) :
    (∫ y, 1 / dist x y ^ 2 ∂normalized μ C) =
      C⁻¹ * ∫ y, 1 / q (euclidCoords x) y ∂μ := by
  have h : Measurable (fun y : X => 1 / dist x y ^ 2) := by fun_prop
  rw [normalized, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le),
    smul_eq_mul,integral_map euclidCoords.symm.continuous.measurable.aemeasurable
      h.aestronglyMeasurable]
  simp_rw [coords_dist]

theorem transport (T : H →L[ℂ] H) (ξ : H) {q₀ : ℂ} {R C : ℝ} (hc : 0 < C)
    (μ : Measure P) [IsFiniteMeasure μ] (h : P → ℝ)
    (hh : ContinuousOn h (closedBall ((q₀,0) : P) (R+1)))
    (rep : ∀ x ∈ closedBall ((q₀,0) : P) (R+1), x.2 ≠ 0 →
      C * AcrossPlane.U T ξ x = h x + ∫ y, 1 / q x y ∂μ) :
    Nonempty (Plane.LocalFormula T ξ q₀ R) := by
  refine ⟨⟨normalized μ C,inferInstance,fun x => C⁻¹ * h (euclidCoords x),
    continuousOn_const.mul (hh.comp euclidCoords.continuous.continuousOn (coords_ball _ _)),?_⟩⟩
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet,
    ae_restrict_of_ae euclid_ae_off] with x hx ho
  have hr := rep (euclidCoords x) (coords_ball q₀ (R+1) hx) ho
  rw [integral_normalized μ hc, ← mul_add, ← hr, inv_mul_cancel_left₀ hc.ne']
  rfl

end Hyponormal.Riesz
