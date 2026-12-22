module

public import Hyponormal.Frames
public import Hyponormal.CutMatrix

@[expose] public section


/-! # Norm convergence of finite covariance operators

An almost maximal finite Hilbert–Schmidt sum controls the squared norm of D
on the orthogonal complement. Apply this estimate to the projection error
of D* x to obtain convergence in operator norm, without a separability assumption.
-/

noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
namespace Hyponormal.Frames
open CutMatrix

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : K →L[ℂ] H} {L : ℝ}

private def mass (D : K →L[ℂ] H) (b : Frame K) : ℝ :=
  ∑ i, ‖D (b.v i)‖ ^ 2

private lemma append_mass (D : K →L[ℂ] H) (b : Frame K) {x : K}
    (hx : ‖x‖ = 1) (ho : ∀ i, ⟪x,b.v i⟫_ℂ = 0) :
    ‖D x‖ ^ 2 + mass D b ∈ Set.range (mass D) := by
  let v : Option b.ι → K := fun i => i.elim x b.v
  have hv : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    rintro (_|i) (_|j)
    · simp [v,inner_self_eq_norm_sq_to_K,hx]
    · simp [v,ho]
    · simp [v,inner_eq_zero_symm.mpr (ho i)]
    · simpa only [v,Option.elim_some,Option.some.injEq] using
        (orthonormal_iff_ite.mp b.orth i j)
  refine ⟨⟨Option b.ι, v, hv⟩, ?_⟩
  change ∑ i : Option b.ι, ‖D (v i)‖ ^ 2 = _
  rw [Fintype.sum_option]
  rfl

/-- A single finite section controls D on its entire orthogonal complement. -/
theorem small_complement (hd : FormDet.HSBdd D L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ b : Frame K, ∀ y : K, (∀ i, ⟪y,b.v i⟫_ℂ = 0) → ‖D y‖ ^ 2 ≤ δ * ‖y‖ ^ 2 := by
  let S := Set.range (mass D)
  have hb : BddAbove S := by
    refine ⟨L, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact hd b.v b.orth
  have hn : S.Nonempty := by
    let b : Frame K := ⟨Fin 0, Fin.elim0, orthonormal_iff_ite.mpr (fun i => Fin.elim0 i)⟩
    exact ⟨mass D b, b, rfl⟩
  obtain ⟨_, ⟨b, rfl⟩, hmax⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) hδ)
  refine ⟨b, fun y hy => ?_⟩
  by_cases hz : y = 0
  · simp [hz]
  let x := (↑‖y‖ : ℂ)⁻¹ • y
  have hx : ‖x‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hz
  have ho : ∀ i, ⟪x,b.v i⟫_ℂ = 0 := by
    intro i
    unfold x
    rw [inner_smul_left,hy,mul_zero]
  have hsmall : ‖D x‖ ^ 2 ≤ δ := by
    linarith only [le_csSup hb (append_mass D b hx ho), hmax]
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hz
  dsimp only [x] at hsmall
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hp.le,
    mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < ‖y‖ ^ 2),mul_comm] at hsmall
  exact hsmall

variable [CompleteSpace K] [CompleteSpace H] {f : Ultrafilter (Frame K)}

private lemma cov_sub (D : K →L[ℂ] H) (b : Frame K) (x : H) :
    (D.comp (adjoint D) - cov D b) x = D (tail b.v (adjoint D x)) := by
  rw [sub_apply,comp_apply,cov_apply,tail,map_sub,map_sum]
  simp only [map_smul,adjoint_inner_right]

private lemma tail_sq (D : K →L[ℂ] H) (b : Frame K) (x : H) :
    ‖tail b.v (adjoint D x)‖ ^ 2 ≤ ‖D (tail b.v (adjoint D x))‖ * ‖x‖ := by
  let y := tail b.v (adjoint D x)
  have h := norm_inner_le_norm (𝕜 := ℂ) (D y) x
  rw [← adjoint_inner_right, ← tail_inner_tail b.orth (adjoint D x) (adjoint D x),
    inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at h
  exact h

/-- Uniform operator norm convergence along any full ultrafilter of frames. -/
theorem cov_limit (hf : Full f) (hd : FormDet.HSBdd D L) :
    Tendsto (fun b => cov D b) (f : Filter (Frame K)) (𝓝 (D.comp (adjoint D))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b₀,hsmall⟩ := small_complement hd (half_pos hε)
  have he : ∀ᶠ b : Frame K in (f : Filter (Frame K)),
      ∀ i, b₀.v i ∈ Submodule.span ℂ (Set.range b.v) :=
    eventually_all.mpr (fun i => hf (b₀.v i))
  filter_upwards [he] with b hb
  rw [dist_eq_norm,norm_sub_rev]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply opNorm_le_bound _ (half_pos hε).le
  intro x
  rw [cov_sub]
  let y := tail b.v (adjoint D x)
  have ho : ∀ i, ⟪y,b₀.v i⟫_ℂ = 0 := by
    intro i
    rw [← tail_inner_tail b.orth (adjoint D x) (b₀.v i),tail_zero b.orth _ (hb i),
      inner_zero_right]
  change ‖D y‖ ≤ _
  by_cases hy : D y = 0
  · rw [hy,norm_zero]
    positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
  rw [← sq, mul_left_comm]
  exact (hsmall y ho).trans (mul_le_mul_of_nonneg_left (tail_sq D b x) (half_pos hε).le)

end Hyponormal.Frames
