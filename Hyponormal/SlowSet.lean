module

public import Hyponormal.LocalFormula
public import Hyponormal.GlobalIncrement

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
noncomputable section
namespace Hyponormal.Plane
open Potential Selection.Stopping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →L[ℂ] H} {ξ : H}

def RieszProperty (T : H →L[ℂ] H) (ξ : H) : Prop :=
  ∀ q : ℂ, ∀ R : ℝ, 0 < R → Nonempty (LocalFormula T ξ q R)

def radial (T : H →L[ℂ] H) (ξ : H) (a : ℂ) (r : ℝ) := U T ξ (pt a r)

/-- The two conclusions of Lemma 5.1 for the concrete operator potential.
The local representation used here is proved in Decomposition.lean. -/
theorem lemma_5_1 (hf : RieszProperty T ξ) :
    ∃ θ : ℂ → ℝ, (∀ a, 0 ≤ θ a) ∧ LocallyIntegrable θ Gaussian.area ∧
      (∀ᵐ a ∂Gaussian.area, Tendsto (fun r => radial T ξ a (r/2) - radial T ξ a r)
        (𝓝[>] 0) (𝓝 (θ a * Real.log 4))) ∧
      ∀ (q : ℂ) (R c : ℝ), 0 < c →
        (∀ᵐ a ∂Gaussian.area.restrict (ball q R), c ≤ θ a) →
        ∀ D : Set ℂ, IsCompact D → D ⊆ ball q R →
        ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ D,
          c * Real.log (1 / r^2) - C ≤ radial T ξ a r := by
  apply global_increment_open
  intro q R hR
  obtain ⟨F⟩ := hf q R hR
  exact ⟨F.density, fun _ => ENNReal.toReal_nonneg, F.integrable, F.increments, F.lower⟩

def Diverges (T : H →L[ℂ] H) (ξ : H) (q : ℂ) (d : ℝ) : Prop :=
  ¬ Summable (fun n => Real.sqrt (∫ a in closedBall q d,
    Correction.err (A T a) (rad_pos n) ξ ^ 2 ∂Gaussian.area))

def Reflected (T : H →L[ℂ] H) (ξ : H) (k : ℕ → ℂ → ℝ) : Prop :=
  ∀ n a, 0 ≤ k (n+1) a - k n a ∧
    k (n+1) a - k n a ≤ Real.log (weight T ξ n a / weight T ξ (n+1) a)

def Slow (T : H →L[ℂ] H) (ξ : H) (E : Set ℂ) (N : ℕ) (ε : ℝ) : Prop :=
  ∀ a ∈ E, ∀ n ≥ N, Real.exp (-ε) * weight T ξ n a ≤ weight T ξ (n+1) a

theorem area_ball (q : ℂ) (d : ℝ) (hd : 0 ≤ d) :
    Gaussian.area (closedBall q d) = ENNReal.ofReal (d^2) := by
  have h := plane_ball q d hd
  rwa [σ, Measure.map_apply isom.continuous.measurable isClosed_closedBall.measurableSet,
    isom.preimage_closedBall] at h

/-- Only ONE Riesz decomposition on a larger ball is needed to obtain
the common set in Corollary 5.2. No density is assumed. -/
theorem corollary_5_2 {q : ℂ} {R d : ℝ} (hd : 0 < d) (hdR : d < R)
    (F : LocalFormula T ξ q R) (hdiv : Diverges T ξ q d)
    {k : ℕ → ℂ → ℝ} (hk : Reflected T ξ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E N, IsCompact E ∧ E ⊆ spectrum ℂ T ∧ 0 < Gaussian.area E ∧
      Slow T ξ E N ε ∧ ∀ a ∈ E, ∀ n ≥ N,
      0 ≤ k (n+1) a - k n a ∧ k (n+1) a - k n a ≤ ε := by
  have hD : Gaussian.area (closedBall q d) < ∞ :=
    (area_ball q d hd.le).trans_lt ENNReal.ofReal_lt_top
  have hpot (c : ℝ) (hc : 0 < c)
      (hθ : ∀ᵐ a ∂Gaussian.area.restrict (closedBall q R), c ≤ F.density a) :
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ a ∈ closedBall q d,
        c * n * Real.log 4 - C ≤ -Real.log (weight T ξ n a) := by
    obtain ⟨C,hC⟩ := F.lower d c hd hdR hc hθ
    refine ⟨C,?_⟩
    filter_upwards [radius_limit.eventually hC] with n hn
    intro a ha
    have h := hn a ha
    rw [← lift_axis,dyadic,log_radius_sq] at h
    linarith only [h]
  have hinc : ∀ᵐ a ∂Gaussian.area.restrict (closedBall q R),
      Tendsto (fun n => Real.log (weight T ξ n a) - Real.log (weight T ξ (n+1) a))
      atTop (𝓝 (F.density a * Real.log 4)) := by
    filter_upwards [F.increments] with a ha
    refine (ha.comp radius_limit).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply]
    rw [← radius_next, ← lift_axis, ← lift_axis, dyadic, dyadic]
    ring
  have hd' (n : ℕ) (a : ℂ) : Correction.err (A T a) (rad_pos n) ξ ^ 2 ≤ weight T ξ n a := by
    rw [Oscillation.weight_eq_b, Correction.b]
    exact le_add_of_nonneg_left (sq_nonneg _)
  obtain ⟨E,N,hE,hsub,hpos,hs⟩ := common_compact_tail (spectrum.isCompact ℂ T)
    hD (weight_pos T ξ) (weight_continuous T ξ) hd' hdiv hpot hinc
    (Oscillation.outside T ξ) hk hε
  exact ⟨E,N,hE,hsub,hpos,fun a ha n hn => (hs a ha n hn).1,
    fun a ha n hn => (hs a ha n hn).2⟩

/-- If only the b estimate is needed, the k assumption disappears. -/
theorem slow_set {q : ℂ} {R d : ℝ} (hd : 0 < d) (hdR : d < R)
    (F : LocalFormula T ξ q R) (hdiv : Diverges T ξ q d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E N, IsCompact E ∧ E ⊆ spectrum ℂ T ∧ 0 < Gaussian.area E ∧ Slow T ξ E N ε := by
  have hk : Reflected T ξ (fun _ _ => 0) := by
    intro n a
    rw [sub_zero]
    exact ⟨le_rfl, Real.log_nonneg ((one_le_div (weight_pos _ _ _ _)).mpr
      (weight_antitone T ξ a (Nat.le_succ n)))⟩
  obtain ⟨E,N,hE,hsub,hpos,hs,_⟩ := corollary_5_2 hd hdR F hdiv hk hε
  exact ⟨E,N,hE,hsub,hpos,hs⟩
end Hyponormal.Plane
