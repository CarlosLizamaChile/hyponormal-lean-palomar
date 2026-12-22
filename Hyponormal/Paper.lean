module

public import Hyponormal.Targets
public import Hyponormal.Dictionary

@[expose] public section


/-! Expanded statements matching the notation of the paper.
All operator orders and all subspace conditions here use mathlib. -/
namespace Hyponormal.Paper
open ContinuousLinearMap
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem invariant_subspace (hi : ¬FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) (ht : T * adjoint T ≤ adjoint T * T) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ x ∈ M, T x ∈ M :=
  Dictionary.main_bridge.mp (Hyponormal.main H) hi T ht

theorem orthogonal_vectors (hi : ¬FiniteDimensional ℂ H)
    (T : H →L[ℂ] H) (ht : T * adjoint T ≤ adjoint T * T)
    (h : (∃ v : H, Dense {x | ∃ p q : Polynomial ℂ,
          (∀ z ∈ spectrum ℂ T, q.eval z ≠ 0) ∧
          Polynomial.aeval T p (Ring.inverse (Polynomial.aeval T q) v) = x}) ∨
        Module.finrank ℂ (LinearMap.range (adjoint T * T - T * adjoint T).toLinearMap) = 1) :
    ∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧ ∀ S : H →L[ℂ] H, S * T = T * S → ⟪S v,y⟫_ℂ = 0 :=
  Dictionary.strong_bridge.mp (Hyponormal.strong H) hi T ht h

end Hyponormal.Paper
