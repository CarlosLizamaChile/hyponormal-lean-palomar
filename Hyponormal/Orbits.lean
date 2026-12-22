module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped InnerProductSpace ComplexConjugate NNReal
open Set Metric ContinuousLinearMap
noncomputable section
namespace Hyponormal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

/-! Sections 1 and 3. Mathlib uses an inner product linear in the second variable.
The vanishing of the inner product is independent of this convention. -/
def IsHyponormal (T : Op) : Prop := ∀ x : H, ‖adjoint T x‖ ≤ ‖T x‖

def HasInvariant (T : Op) : Prop :=
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
    ∀ x ∈ M, T x ∈ M

def HasHyperinvariant (T : Op) : Prop :=
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
    ∀ S : Op, Commute S T → ∀ x ∈ M, S x ∈ M

def PairExists (T : Op) : Prop :=
  ∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧ ∀ S : Op, Commute S T → ⟪S v, y⟫_ℂ = 0

def orbit (T : Op) (v : H) : Submodule ℂ H where
  carrier := {x | ∃ S : Op, Commute S T ∧ S v = x}
  zero_mem' := ⟨0, Commute.zero_left _, rfl⟩
  add_mem' := by
    rintro _ _ ⟨S,hS,rfl⟩ ⟨U,hU,rfl⟩
    exact ⟨S+U,hS.add_left hU,rfl⟩
  smul_mem' := by
    rintro a _ ⟨S,hS,rfl⟩
    exact ⟨a • S,hS.smul_left a,rfl⟩

omit [CompleteSpace H] in
theorem self_mem_orbit (T : Op) (x : H) : x ∈ orbit T x :=
  ⟨1, Commute.one_left _, rfl⟩

omit [CompleteSpace H] in
theorem orbit_closure_invariant {T S : Op} (hS : Commute S T) (v : H) :
    ∀ x ∈ (orbit T v).topologicalClosure, S x ∈ (orbit T v).topologicalClosure := by
  have h : MapsTo S (orbit T v : Set H) (orbit T v : Set H) := by
    rintro _ ⟨U, hU, rfl⟩
    exact ⟨S * U, hS.mul_left hU, rfl⟩
  exact h.closure S.continuous

theorem orthogonal_pair_iff_hyperinvariant (T : Op) :
    PairExists T ↔ HasHyperinvariant T := by
  constructor
  · rintro ⟨v,y,hv,hy,h⟩
    refine ⟨(orbit T v).topologicalClosure, Submodule.isClosed_topologicalClosure _,
      ?_, ?_, fun _ hS => orbit_closure_invariant hS v⟩
    · have a := (orbit T v).le_topologicalClosure (self_mem_orbit T v)
      intro he
      rw [he] at a
      exact hv a
    · have hc : IsClosed {x : H | ⟪x,y⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hs : (orbit T v : Set H) ⊆ {x : H | ⟪x,y⟫_ℂ = 0} := by
        rintro _ ⟨S,hS,rfl⟩
        exact h S hS
      intro he
      have hy' : y ∈ (orbit T v).topologicalClosure := by simp [he]
      exact hy (inner_self_eq_zero.mp (closure_minimal hs hc hy'))
  · rintro ⟨M,hM,hb,ht,h⟩
    let _ : CompleteSpace M := hM.isComplete.completeSpace_coe
    obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show Mᗮ ≠ ⊥ from fun e => ht (Submodule.orthogonal_eq_bot_iff.mp e))
    exact ⟨v,y,hv0,hy0,fun S hS => (M.mem_orthogonal y).mp hy _ (h S hS v hv)⟩

omit [CompleteSpace H] in
theorem hyper_implies_invariant {T : Op} (h : HasHyperinvariant T) : HasInvariant T := by
  obtain ⟨M,hc,hb,ht,hinv⟩ := h
  exact ⟨M,hc,hb,ht,hinv T (Commute.refl T)⟩

def Transitive (T : Op) : Prop := ∀ v : H, v ≠ 0 → Dense (orbit T v : Set H)

theorem transitive_of_no_pair {T : Op} (h : ¬ PairExists T) : Transitive T := by
  intro v hv
  have ht : (orbit T v).topologicalClosure = ⊤ := by
    by_contra hh
    apply h
    apply (orthogonal_pair_iff_hyperinvariant T).mpr
    refine ⟨_, Submodule.isClosed_topologicalClosure (orbit T v), ?_, hh,
      fun _ hS => orbit_closure_invariant hS v⟩
    have a := (orbit T v).le_topologicalClosure (self_mem_orbit T v)
    intro e
    rw [e] at a
    exact hv a
  intro x
  change x ∈ (orbit T v).topologicalClosure
  simp [ht]

/-- Polynomial cyclicity is stated directly via polynomial functional calculus. -/
def polyOrbit (T : Op) (v : H) : Submodule ℂ H where
  carrier := Set.range fun p : Polynomial ℂ => Polynomial.aeval T p v
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,by simp⟩
  smul_mem' := by
    rintro a _ ⟨p,rfl⟩
    exact ⟨a • p,by simp⟩

def Cyclic (T : Op) : Prop := ∃ v : H, Dense (polyOrbit T v : Set H)

/-- A denominator is admitted if its value at T is invertible. -/
def RationallyCyclic (T : Op) : Prop :=
  ∃ v : H, Dense {x | ∃ p q : Polynomial ℂ, ∃ B : Op,
    B * Polynomial.aeval T q = 1 ∧ Polynomial.aeval T q * B = 1 ∧
      Polynomial.aeval T p (B v) = x}

omit [CompleteSpace H] in
theorem cyclic_to_rational {T : Op} (h : Cyclic T) : RationallyCyclic T := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v,hv.mono ?_⟩
  rintro _ ⟨p,rfl⟩
  exact ⟨p,1,1,by simp,by simp,by simp⟩

omit [CompleteSpace H] in
theorem invariant_of_not_cyclic [Nontrivial H] {T : Op} (h : ¬ Cyclic T) :
    HasInvariant T := by
  obtain ⟨v,hv⟩ := exists_ne (0 : H)
  refine ⟨(polyOrbit T v).topologicalClosure, Submodule.isClosed_topologicalClosure _, ?_, ?_, ?_⟩
  · have a := (polyOrbit T v).le_topologicalClosure (show v ∈ polyOrbit T v from
      ⟨1,by simp⟩)
    intro he
    rw [he] at a
    exact hv a
  · intro he
    apply h
    refine ⟨v,fun x => ?_⟩
    change x ∈ (polyOrbit T v).topologicalClosure
    simp [he]
  · have hm : MapsTo T (polyOrbit T v : Set H) (polyOrbit T v : Set H) := by
      rintro _ ⟨p,rfl⟩
      exact ⟨Polynomial.X * p,by simp [ContinuousLinearMap.mul_def]⟩
    exact hm.closure T.continuous

/-- The exact reduction in §1. The rationally cyclic case is an explicit premise. -/
theorem main_of_rational_case [Nontrivial H] (T : Op)
    (caseR : RationallyCyclic T → PairExists T) : HasInvariant T := by
  by_cases hc : Cyclic T
  · exact hyper_implies_invariant ((orthogonal_pair_iff_hyperinvariant T).mp
      (caseR (cyclic_to_rational hc)))
  · exact invariant_of_not_cyclic hc

end Hyponormal
