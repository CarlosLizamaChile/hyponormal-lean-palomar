module

public import Hyponormal.ContinuousIncrement

@[expose] public section


/-!
# Gluing the plane densities of Lemma 5.1

A countable exhaustion suffices to obtain a single, locally integrable
density. To identify local densities on overlaps we use uniqueness of the
full radial limit. The μ₀ measures on two different disks do not have to
be named or identified in this argument.
-/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology

namespace Hyponormal.Potential

variable {σ : Measure ℂ} {u : ℂ → ℝ → ℝ}

/-- A global density agrees almost everywhere on each disk with its local
representative as soon as the radial increments give the same limits. -/
theorem density_agrees {θ ψ : ℂ → ℝ} {E : Set ℂ}
    (hθ : ∀ᵐ a ∂σ, Tendsto (fun r => u a (r/2) - u a r) (𝓝[>] 0)
      (𝓝 (θ a * Real.log 4)))
    (hψ : ∀ᵐ a ∂σ.restrict E, Tendsto (fun r => u a (r/2) - u a r) (𝓝[>] 0)
      (𝓝 (ψ a * Real.log 4))) :
    ψ =ᶠ[ae (σ.restrict E)] θ := by
  filter_upwards [ae_restrict_of_ae hθ, hψ] with a ha hb
  exact mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 4)).ne'
    (tendsto_nhds_unique hb ha)

/-- Part (5.1) of Lemma 5.1 and the uniform lower estimate, on all disks
at once. All increment limits concern r ↓ 0 through the positive reals. -/
theorem global_increment
    (hlocal : ∀ q : ℂ, ∀ R : ℝ, 0 < R → ∃ θ : ℂ → ℝ, (∀ a, 0 ≤ θ a) ∧
      Integrable θ σ ∧
      (∀ᵐ a ∂σ.restrict (closedBall q R), Tendsto
        (fun r => u a (r/2) - u a r) (𝓝[>] 0) (𝓝 (θ a * Real.log 4))) ∧
      ∀ d c : ℝ, 0 < d → d < R → 0 < c →
        (∀ᵐ a ∂σ.restrict (closedBall q R), c ≤ θ a) →
          ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ closedBall q d,
            c * (-Real.log (r^2)) - C ≤ u a r) :
    ∃ θ : ℂ → ℝ, (∀ a, 0 ≤ θ a) ∧ LocallyIntegrable θ σ ∧
      (∀ᵐ a ∂σ, Tendsto (fun r => u a (r/2) - u a r) (𝓝[>] 0)
        (𝓝 (θ a * Real.log 4))) ∧
      ∀ (q : ℂ) (R d c : ℝ), 0 < d → d < R → 0 < c →
        (∀ᵐ a ∂σ.restrict (closedBall q R), c ≤ θ a) →
          ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ closedBall q d,
            c * (-Real.log (r^2)) - C ≤ u a r := by
  let R : ℕ → ℝ := fun n => (n:ℝ)+1
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  choose ψ hψ using fun n => hlocal 0 (R n) (hR n)
  have hcover (a : ℂ) : ∃ n : ℕ, a ∈ closedBall (0:ℂ) (R n) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (dist a 0)
    exact ⟨n, mem_closedBall.mpr (hn.le.trans (le_add_of_nonneg_right zero_le_one))⟩
  choose N hN using hcover
  let θ := fun a => ψ (N a) a
  have hall : ∀ᵐ a ∂σ, ∀ n, a ∈ closedBall (0:ℂ) (R n) →
      Tendsto (fun r => u a (r/2) - u a r) (𝓝[>] 0) (𝓝 (ψ n a * Real.log 4)) := by
    refine ae_all_iff.mpr fun n => ?_
    exact (ae_restrict_iff' measurableSet_closedBall).mp (hψ n).2.2.1
  have hθ : ∀ᵐ a ∂σ, Tendsto (fun r => u a (r/2) - u a r) (𝓝[>] 0)
      (𝓝 (θ a * Real.log 4)) := hall.mono fun a ha => ha (N a) (hN a)
  refine ⟨θ, fun a => (hψ (N a)).1 a, ?_, hθ, ?_⟩
  · intro a
    obtain ⟨ψa,_,hi,hl,_⟩ := hlocal a 1 zero_lt_one
    exact ⟨closedBall a 1, closedBall_mem_nhds a zero_lt_one,
      hi.integrableOn.congr_fun_ae (density_agrees hθ hl)⟩
  · intro q R d c hd hdR hc hθc
    obtain ⟨ψq,_,_,hl,hlo⟩ := hlocal q R (hd.trans hdR)
    apply hlo d c hd hdR hc
    filter_upwards [density_agrees hθ hl, hθc] with a ha ha'
    exact ha.symm ▸ ha'


/-- Uniformity on every compact subset of the open disk on which the
density is bounded below. In particular this applies to the closure of
any relatively compact subdisk. -/
theorem open_disk_lower {θ : ℂ → ℝ}
    (hlower : ∀ (q : ℂ) (R d c : ℝ), 0 < d → d < R → 0 < c →
      (∀ᵐ a ∂σ.restrict (closedBall q R), c ≤ θ a) →
        ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ closedBall q d,
          c * (-Real.log (r^2)) - C ≤ u a r)
    (q : ℂ) (R c : ℝ) (hc : 0 < c)
    (hθc : ∀ᵐ a ∂σ.restrict (ball q R), c ≤ θ a)
    (D : Set ℂ) (hD : IsCompact D) (hsub : D ⊆ ball q R) :
    ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ D,
      c * Real.log (1 / r^2) - C ≤ u a r := by
  rcases D.eq_empty_or_nonempty with he|hne
  · exact ⟨0, Eventually.of_forall fun _ a ha => False.elim (by simp [he] at ha)⟩
  obtain ⟨a,ha,hm⟩ := hD.exists_isMaxOn hne
    (f := fun a => dist a q) (continuous_id.dist continuous_const).continuousOn
  obtain ⟨d,hd,hdR⟩ := exists_between (mem_ball.mp (hsub ha))
  obtain ⟨R',hR',hle⟩ := exists_between hdR
  obtain ⟨C,hC⟩ := hlower q R' d c (dist_nonneg.trans_lt hd) hR' hc
    (ae_restrict_of_ae_restrict_of_subset (closedBall_subset_ball hle) hθc)
  refine ⟨C, hC.mono fun r hr b hb => ?_⟩
  rw [one_div, Real.log_inv]
  exact hr b (mem_closedBall.mpr (le_trans (hm hb) hd.le))

/-- Both conclusions in the open-disk formulation of Lemma 5.1. -/
theorem global_increment_open
    (hlocal : ∀ q : ℂ, ∀ R : ℝ, 0 < R → ∃ θ : ℂ → ℝ, (∀ a, 0 ≤ θ a) ∧
      Integrable θ σ ∧
      (∀ᵐ a ∂σ.restrict (closedBall q R), Tendsto
        (fun r => u a (r/2) - u a r) (𝓝[>] 0) (𝓝 (θ a * Real.log 4))) ∧
      ∀ d c : ℝ, 0 < d → d < R → 0 < c →
        (∀ᵐ a ∂σ.restrict (closedBall q R), c ≤ θ a) →
          ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ closedBall q d,
            c * (-Real.log (r^2)) - C ≤ u a r) :
    ∃ θ : ℂ → ℝ, (∀ a, 0 ≤ θ a) ∧ LocallyIntegrable θ σ ∧
      (∀ᵐ a ∂σ, Tendsto (fun r => u a (r/2) - u a r) (𝓝[>] 0)
        (𝓝 (θ a * Real.log 4))) ∧
      ∀ (q : ℂ) (R c : ℝ), 0 < c →
        (∀ᵐ a ∂σ.restrict (ball q R), c ≤ θ a) →
          ∀ D : Set ℂ, IsCompact D → D ⊆ ball q R →
            ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ D,
              c * Real.log (1 / r^2) - C ≤ u a r := by
  obtain ⟨θ,hθ,hi,hl,hlo⟩ := global_increment hlocal
  exact ⟨θ,hθ,hi,hl,open_disk_lower hlo⟩

end Hyponormal.Potential
