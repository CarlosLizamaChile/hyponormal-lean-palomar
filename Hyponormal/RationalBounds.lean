module

public import Hyponormal.Reduction
public import Hyponormal.CutOrder
public import Hyponormal.CutMatrix

@[expose] public section


/-! The rationally cyclic case of Lemma 2.2 via finite sections only.
The argument does not assume a Fredholm determinant, trace-norm convergence,
or harmonicity of any logarithm. The determinant functional used here is
the supremum over orthonormal finite sections. -/

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section
namespace Hyponormal.Reduction
open FormDet Correction

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {T : H →L[ℂ] H} {D : F →L[ℂ] H}

theorem rational_factor_bound (hc : RationallyCyclic T)
    (hD : commutator T = D.comp (adjoint D)) : HSBdd D (‖T‖^2) := by
  have he (x : H) : ‖adjoint D x‖^2 = ‖T x‖^2 - ‖adjoint T x‖^2 := by
    have Hx := commutator_form T x
    rw [hD,comp_apply,← adjoint_inner_right D,inner_self_eq_norm_sq_to_K] at Hx
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact Hx
  intro ι _ f hf
  exact factor_estimate hc D he hf

theorem shifted_factor (hD : commutator T = D.comp (adjoint D)) (a : ℂ) :
    commutator (Hyponormal.A T a) = D.comp (adjoint D) := by
  rw [← Oscillation.point_eq_A]
  have hh := LocalTree.comm_shift hD a
  rw [commutator,sub_eq_iff_eq_add,add_comm]
  exact hh

/-- The section supremum of the inverse on a finite-dimensional trial
space equals precisely the ratio of the two compressed determinants. -/
theorem ratio_eq (hD : commutator T = D.comp (adjoint D)) (a : ℂ)
    {r : ℝ} (hr : 0 < r) (E : Submodule ℂ H) [FiniteDimensional ℂ E] :
    finiteRatio E (stdOrthonormalBasis ℂ E) T a r =
    FormDet.det (CutOrder.W E (Hyponormal.A T a) D hr) := by
  have h := CutMatrix.greatest E (stdOrthonormalBasis ℂ E)
    (Hyponormal.A T a) D hr (shifted_factor hD a)
  exact h.csSup_eq.symm

/-- The exact finite ratios converge to the supremum. This is valid for
any approximating net with strongly convergent orthogonal projections. -/
theorem convergence {I : Type*} {l : Filter I}
    (U : I → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (U i)]
    (hU : ∀ y, Tendsto (fun i => ‖perpPart (U i) y‖) l (𝓝 0))
    (hD : commutator T = D.comp (adjoint D)) {L : ℝ} (hb : HSBdd D L)
    (a : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun i => finiteRatio (U i) (stdOrthonormalBasis ℂ (U i)) T a r)
      l (𝓝 (FormDet.det (J (Hyponormal.A T a) D hr))) := by
  simp_rw [ratio_eq hD a hr]
  exact CutOrder.tendsto_det U hU _ D hr (J_bounded _ _ _ hb)

/-- Lemma 2.2 in the finite-section formulation, for arbitrary factor space. -/
theorem lemma_2_2 (ht : IsHyponormal T) (hc : RationallyCyclic T)
    (hD : commutator T = D.comp (adjoint D)) :
    HSBdd D (‖T‖^2) ∧
    (∀ a : ℂ, ∀ r : ℝ, ∀ hr : 0 < r,
      1 ≤ FormDet.det (J (Hyponormal.A T a) D hr) ∧
      FormDet.det (J (Hyponormal.A T a) D hr) ≤ 1 + ‖T‖^2/r^2) ∧ TwoRadii T D := by
  have hb : HSBdd D (‖T‖^2) := rational_factor_bound hc hD
  obtain ⟨s,U,hU,_,hp,_,hbnd⟩ := Galerkin.simultaneous hc ht
  let d (a : ℂ) (r : ℝ) := if hr : 0 < r then
    FormDet.det (J (Hyponormal.A T a) D hr) else 0
  have lim (a : ℂ) (r : ℝ) (hr : 0 < r) : Tendsto (fun i =>
      finiteRatio (U i) (stdOrthonormalBasis ℂ (U i)) T a r)
      atTop (𝓝 (d a r)) := by
    simp only [d, dite_eq_left hr]
    exact convergence U hp hD hb a hr
  refine ⟨hb,?_,?_⟩
  · intro a r hr
    have h := hbnd a (d a) (lim a) r r hr le_rfl
    simp only [d,dite_eq_left hr] at h
    exact ⟨h.1,h.2.1⟩
  · intro a r R hr hR hle
    have h := (hbnd a (d a) (lim a) r R hr hle).2.2
    simpa only [d,dite_eq_left hr,dite_eq_left hR] using h
end Hyponormal.Reduction
