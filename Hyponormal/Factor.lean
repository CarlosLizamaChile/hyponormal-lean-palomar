module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Hyponormal.Trace

@[expose] public section

open scoped InnerProductSpace ComplexConjugate NNReal
open Set Metric ContinuousLinearMap
noncomputable section
namespace Hyponormal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

def commutator (T : Op) : Op := adjoint T * T - T * adjoint T

theorem commutator_form (T : Op) (x : H) :
    ⟪commutator T x,x⟫_ℂ = ((‖T x‖^2 - ‖adjoint T x‖^2 : ℝ) : ℂ) := by
  rw [commutator, sub_apply, inner_sub_left, mul_apply_eq_comp, mul_apply_eq_comp, adjoint_inner_left,
    ← adjoint_inner_right T (adjoint T x) x, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
  rfl

theorem commutator_positive {T : Op} (h : IsHyponormal T) :
    (commutator T).IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  rw [commutator_form]
  change ((Complex.ofReal _).re : ℂ) = _ ∧ 0 ≤ (Complex.ofReal _).re
  rw [Complex.ofReal_re]
  exact ⟨rfl, sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h x) 2)⟩

theorem commutator_factor {T : Op} (h : IsHyponormal T) :
    ∃ D : Op, commutator T = D * adjoint D ∧
       ∀ x : H, ‖adjoint D x‖^2 = ‖T x‖^2 - ‖adjoint T x‖^2 := by
  have hp := commutator_positive h
  obtain ⟨D,hD,_,hD2⟩ :=
    CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hp.isSelfAdjoint hp.spectrumRestricts
  have he : commutator T = D * adjoint D := by
    rw [← star_eq_adjoint, hD.star_eq, hD2]
  refine ⟨D,he,?_⟩
  intro x
  have Hx := commutator_form T x
  rw [he, mul_apply_eq_comp, ← adjoint_inner_right D, inner_self_eq_norm_sq_to_K] at Hx
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact Hx

/-- Trace bound for a positive commutator, expressed as its finite orthonormal
sums. The factorization used by 'trace_test' is constructed, not postulated. -/
theorem rational_trace {T : Op} (ht : IsHyponormal T) (hc : RationallyCyclic T)
    {ι : Type*} [Fintype ι] {v : ι → H} (hv : Orthonormal ℂ v) :
    ∑ i, (‖T (v i)‖^2 - ‖adjoint T (v i)‖^2) ≤ ‖T‖^2 := by
  obtain ⟨D,_,hD⟩ := commutator_factor ht
  exact trace_test hc D hD hv
end Hyponormal
