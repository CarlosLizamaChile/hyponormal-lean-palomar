module

public import Hyponormal.Plane
public import Hyponormal.ContinuousIncrement

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section
namespace Hyponormal.Plane
open Potential Selection.Stopping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! §5: the only local potential-theoretic input is the representation (5.3),
almost everywhere on a larger ball. The measure is split in the proof.
Even the harmonicity of the remainder is not needed. -/

structure LocalFormula (T : H →L[ℂ] H) (ξ : H) (q : ℂ) (R : ℝ) where
  μ : Measure X
  finite : IsFiniteMeasure μ
  h : X → ℝ
  cont : ContinuousOn h (closedBall (axis q) (R+1))
  rep : ∀ᵐ y ∂(volume.restrict (closedBall (axis q) (R+1))),
    U T ξ y = h y + ∫ x, 1 / dist y x ^ 2 ∂μ

namespace LocalFormula
variable {T : H →L[ℂ] H} {ξ : H} {q : ℂ} {R : ℝ} (F : LocalFormula T ξ q R)
attribute [instance] LocalFormula.finite

def axialMass := F.μ.restrict (Set.range axis)
def otherMass := F.μ.restrict (Set.range axis)ᶜ
instance : IsFiniteMeasure F.axialMass := by unfold axialMass; infer_instance
instance : IsFiniteMeasure F.otherMass := by unfold otherMass; infer_instance

lemma axis_meas : MeasurableSet (Set.range axis) :=
  isom.isClosedEmbedding.isClosed_range.measurableSet

theorem singular : F.otherMass ⟂ₘ σ := by
  refine ⟨Set.range axis, axis_meas, ?_, ae_iff.mp on_axis⟩
  rw [otherMass, Measure.restrict_apply axis_meas, inter_compl_self, measure_empty]

lemma pyth (a : X) (r : ℝ) : ∀ᵐ x ∂F.axialMass,
    dist x (lift a r)^2 = dist x a^2 + r^2 := by
  filter_upwards [ae_restrict_mem axis_meas] with x hx
  obtain ⟨b,rfl⟩ := hx
  exact pythagoras b a r

lemma tube (a : X) (ha : a ∈ closedBall (axis q) R) :
    closedBall a 1 ⊆ closedBall (axis q) (R+1) := by
  intro y hy
  rw [mem_closedBall] at ha hy ⊢
  linarith [dist_triangle y a (axis q)]

theorem averages (κ : ℝ) (hk : 0 < κ) (hk' : κ < 1/2) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ closedBall (axis q) R,
     |U T ξ (lift a r) - (F.h a + ∫ x, ballKernel volume (lift a r) (κ*r) x
        ∂(F.axialMass + F.otherMass))| ≤ -4 * Real.log (1-κ) + η := by
  rw [axialMass, otherMass, Measure.restrict_add_restrict_compl axis_meas]
  exact average_of_riesz vol_pos vol_ball (isCompact_closedBall _ _) tube
    (fun a _ => lift_le a) F.cont F.rep (fun a _ => oscillation T ξ a) κ hk hk' η hη

def density (a : ℂ) : ℝ := (F.axialMass.rnDeriv σ (axis a)).toReal

theorem integrable : Integrable F.density Gaussian.area :=
  (density_integrable F.axialMass σ).comp_measurable isom.continuous.measurable

theorem increments :
    ∀ᵐ a ∂Gaussian.area.restrict (closedBall q R),
      Tendsto (fun r : ℝ => U T ξ (pt a (((r/2 : ℝ) : ℂ))) - U T ξ (pt a r)) (𝓝[>] 0)
        (𝓝 (F.density a * Real.log 4)) := by
  have hlim := increments_from_ball_averages (Ω := closedBall (axis q) R)
    (u := fun a r => U T ξ (lift a r)) (h := fun a _ => F.h a)
    vol_pos vol_ball isClosed_closedBall.measurableSet F.singular area_ae
    (fun a _ => lift_le a) (fun a _ r _ => F.pyth a r)
    (fun _ _ => continuousAt_const) F.averages
  rw [σ, Measure.restrict_map isom.continuous.measurable isClosed_closedBall.measurableSet,
    isom.preimage_closedBall] at hlim
  filter_upwards [ae_of_ae_map isom.continuous.measurable.aemeasurable hlim] with a ha
  simpa only [lift_axis, density, σ] using ha

theorem lower (d c : ℝ) (_hd : 0 < d) (hdR : d < R) (hc : 0 < c)
    (hθ : ∀ᵐ a ∂Gaussian.area.restrict (closedBall q R), c ≤ F.density a) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ closedBall q d,
      c * (-Real.log (r^2)) - C ≤ U T ξ (pt a r) := by
  have hθ' : ∀ᵐ a ∂σ.restrict (closedBall (axis q) R), c ≤ (F.axialMass.rnDeriv σ a).toReal := by
    rw [show σ.restrict (closedBall (axis q) R) =
        (Gaussian.area.restrict (closedBall q R)).map axis by
      rw [σ, Measure.restrict_map isom.continuous.measurable isClosed_closedBall.measurableSet,
        isom.preimage_closedBall]]
    exact (ae_map_iff isom.continuous.measurable.aemeasurable
      (measurableSet_le measurable_const
        (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)))).mpr hθ
  let D := axis '' closedBall q d
  have hsub (a : X) (ha : a ∈ D) :
      closedBall a (R-d) ⊆ closedBall (axis q) R := by
    obtain ⟨w,hw,rfl⟩ := ha
    intro y hy
    rw [mem_closedBall] at hw hy ⊢
    have h := dist_triangle y (axis w) (axis q)
    rw [isom.dist_eq] at h
    linarith
  have harea (a : X) (ha : a ∈ D) : ∀ t : ℝ, 0 ≤ t →
      σ (closedBall a t) = ENNReal.ofReal (t^2) := by
    obtain ⟨w,_,rfl⟩ := ha
    exact plane_ball w
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).bddBelow_image F.cont
  have hb (a : X) (ha : a ∈ D) : B ≤ F.h a := by
    have ha' := hsub a ha (mem_closedBall_self (sub_nonneg.mpr hdR.le))
    exact hB (mem_image_of_mem _ (tube a ha' (mem_closedBall_self zero_le_one)))
  obtain ⟨C,hC⟩ := lower_from_ball_averages (Ω := closedBall (axis q) R)
    (u := fun a r => U T ξ (lift a r)) (h := fun a _ => F.h a)
    vol_pos vol_ball isClosed_closedBall.measurableSet
    (fun a _ r _ => F.pyth a r) F.averages (sub_pos.mpr hdR) hc hsub harea
    (Eventually.of_forall (fun _ => hb)) hθ'
  refine ⟨C,?_⟩
  filter_upwards [hC] with r hr
  intro a ha
  rw [← lift_axis]
  exact hr (axis a) (mem_image_of_mem _ ha)

end LocalFormula
end Hyponormal.Plane
