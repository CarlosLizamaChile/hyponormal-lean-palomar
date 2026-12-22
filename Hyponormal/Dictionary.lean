module

public import Hyponormal.Endgame
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

@[expose] public section


/-! # Correspondence with the statements of Theorems 1.1 and 1.2

We express hyponormality in the operator order, identify invertibility
of polynomial denominators with nonvanishing on the spectrum, and
measure rank by the dimension of the range. The last two equivalences
expand the target predicates for arbitrary complex Hilbert spaces.
Mathlib's inner product is linear in its second argument. Conjugating
the orthogonality equation leaves its vanishing unchanged.
-/

namespace Hyponormal.Dictionary
open ContinuousLinearMap
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

theorem positivity_bridge (T : Op) : IsHyponormal T ↔ (Hyponormal.commutator T).IsPositive := by
  refine ⟨commutator_positive,fun h x => ?_⟩
  have hp := (((isPositive_iff_complex _).mp h) x).2
  rw [commutator_form] at hp
  change 0 ≤ ‖T x‖^2 - ‖adjoint T x‖^2 at hp
  exact le_of_sq_le_sq (sub_nonneg.mp hp) (norm_nonneg _)

theorem inverse_bridge [Nontrivial H] (T : Op) (q : Polynomial ℂ) :
    (∃ B : Op, B * Polynomial.aeval T q = 1 ∧ Polynomial.aeval T q * B = 1) ↔
    ∀ z ∈ spectrum ℂ T, q.eval z ≠ 0 := by
  rw [show (∃ B : Op, B * Polynomial.aeval T q = 1 ∧ Polynomial.aeval T q * B = 1) ↔
       IsUnit (Polynomial.aeval T q) from by rw [isUnit_iff_exists]; simp_rw [and_comm],
    ← spectrum.zero_notMem_iff ℂ, spectrum.map_polynomial_aeval]
  simp


theorem rank_bridge (T : Op) : RankOne T ↔
    Module.finrank ℂ (LinearMap.range (Hyponormal.commutator T).toLinearMap) = 1 := by
  constructor
  · rintro ⟨e,he,h⟩
    rw [h]
    exact finrank_span_singleton he
  · intro h
    obtain ⟨e,he,hh⟩ := finrank_eq_one_iff'.mp h
    refine ⟨e.val, fun h0 => he (Subtype.ext h0), le_antisymm ?_ ?_⟩
    · intro w hw
      obtain ⟨c,hc⟩ := hh ⟨w,hw⟩
      exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr e.property)

theorem rational_bridge [Nontrivial H] (T : Op) :
    RationallyCyclic T ↔ ∃ v : H, Dense {x | ∃ p q : Polynomial ℂ,
      (∀ z ∈ spectrum ℂ T, q.eval z ≠ 0) ∧
      Polynomial.aeval T p (Ring.inverse (Polynomial.aeval T q) v) = x} := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v,hv.mono ?_⟩
    rintro x ⟨p,q,B,h₁,h₂,rfl⟩
    have hu : IsUnit (Polynomial.aeval T q) := isUnit_iff_exists.mpr ⟨B,h₂,h₁⟩
    have hB : Ring.inverse (Polynomial.aeval T q) = B :=
      left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hu) h₂
    exact ⟨p,q,(inverse_bridge T q).mp ⟨B,h₁,h₂⟩,by rw [hB]⟩
  · rintro ⟨v,hv⟩
    refine ⟨v,hv.mono ?_⟩
    rintro x ⟨p,q,hq,rfl⟩
    obtain ⟨B,h₁,h₂⟩ := (inverse_bridge T q).mpr hq
    have hu : IsUnit (Polynomial.aeval T q) := isUnit_iff_exists.mpr ⟨B,h₂,h₁⟩
    exact ⟨p,q,_,Ring.inverse_mul_cancel _ hu,Ring.mul_inverse_cancel _ hu,rfl⟩

theorem order_bridge (T : Op) :
    IsHyponormal T ↔ T * adjoint T ≤ adjoint T * T :=
  positivity_bridge T

theorem main_bridge :
    MainClaim H ↔
      (¬FiniteDimensional ℂ H → ∀ T : Op, T * adjoint T ≤ adjoint T * T →
        ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
          ∀ x ∈ M, T x ∈ M) := by
  unfold MainClaim HasInvariant
  simp_rw [order_bridge]

theorem strong_bridge :
    StrongClaim H ↔
      (¬FiniteDimensional ℂ H → ∀ T : Op, T * adjoint T ≤ adjoint T * T →
        (∃ v : H, Dense {x | ∃ p q : Polynomial ℂ,
          (∀ z ∈ spectrum ℂ T, q.eval z ≠ 0) ∧
          Polynomial.aeval T p (Ring.inverse (Polynomial.aeval T q) v) = x}) ∨
        Module.finrank ℂ (LinearMap.range (adjoint T * T - T * adjoint T).toLinearMap) = 1 →
        ∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧ ∀ S : Op, S * T = T * S → ⟪S v,y⟫_ℂ = 0) := by
  unfold StrongClaim
  refine forall_congr' fun hi => ?_
  have : Nontrivial H := by
    rcases subsingleton_or_nontrivial H with hs | hn
    · exfalso
      apply hi
      refine ⟨⟨∅,?_⟩⟩
      apply Submodule.eq_top_iff'.mpr
      intro x
      rw [Subsingleton.elim x (0 : H)]
      exact Submodule.zero_mem _
    · exact hn
  simp_rw [order_bridge,rational_bridge,rank_bridge]
  rfl

end Hyponormal.Dictionary
