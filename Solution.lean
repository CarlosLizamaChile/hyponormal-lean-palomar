module

public import Hyponormal
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section


/-! Prove the three review targets using the Hyponormal development.
The predicates below repeat the definitions in Challenge.lean so that
the two modules can be elaborated and compared independently. -/
noncomputable section
namespace Review
open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Theorem 1.1 with explicit witnesses for both strict inclusions. -/
def invariant (T : H →L[ℂ] H) : Prop :=
  ¬ FiniteDimensional ℂ H → (∀ x : H, ‖adjoint T x‖ ≤ ‖T x‖) →
  ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧
    (∃ x : H, x ∈ M ∧ x ≠ 0) ∧ (∃ y : H, y ∉ M) ∧ ∀ x ∈ M, T x ∈ M

/-- Theorem 1.2, including the hyperinvariance of the orbit closure of
the very same v. Commutation in the conclusion is written pointwise. -/
def hyper (T : H →L[ℂ] H) : Prop :=
  ¬ FiniteDimensional ℂ H → (∀ x : H, ‖adjoint T x‖ ≤ ‖T x‖) →
  ((∃ x : H, Dense {w | ∃ p q : Polynomial ℂ,
    (∀ z ∈ spectrum ℂ T, q.eval z ≠ 0) ∧
    Polynomial.aeval T p (Ring.inverse (Polynomial.aeval T q) x) = w}) ∨
   Module.finrank ℂ (LinearMap.range (adjoint T * T - T * adjoint T).toLinearMap) = 1) →
  ∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧
    (∀ S : H →L[ℂ] H, (∀ z, S (T z) = T (S z)) → ⟪S v,y⟫_ℂ = 0) ∧
    ∃ M : Submodule ℂ H,
      (M : Set H) = closure {x | ∃ S : H →L[ℂ] H, S * T = T * S ∧ S v = x} ∧
      IsClosed (M : Set H) ∧ v ∈ M ∧ y ∉ M ∧
      ∀ S : H →L[ℂ] H, S * T = T * S → ∀ x ∈ M, S x ∈ M

/-- The regularized perturbation on the space of the factor D. -/
def J (T : H →L[ℂ] H) (D : K →L[ℂ] H) (a : ℂ) (r : ℝ) : K →L[ℂ] K :=
  let A := algebraMap ℂ (H →L[ℂ] H) a - T
  let R := Ring.inverse (A * adjoint A + r^2 • (1 : H →L[ℂ] H))
  1 + (adjoint D).comp (R.comp D)

/-- Finite sections are indexed by finite subsets of any Hilbert basis.
The enumeration is simultaneous in the rows and columns. -/
def sectionDet {κ : Type*} (b : HilbertBasis κ ℂ K) (B : K →L[ℂ] K) (s : Finset κ) : ℝ :=
  let f := fun i : Fin s.card => b (s.equivFin.symm i).val
  (Matrix.of (fun i j : Fin s.card => ⟪f i,B (f j)⟫_ℂ)).det.re

/-- Theorem 2.1 in a factorized form, including the canonical choice.
Trace class of the positive self-commutator is stated by summability.
The determinant is defined through ordinary finite matrix determinants. -/
def criterion {ι κ : Type*} (T : H →L[ℂ] H) (D : K →L[ℂ] H)
    (e : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ K) (Λ : ℝ) : Prop :=
  (∀ x : H, ‖adjoint T x‖ ≤ ‖T x‖) →
  (∀ c : ℂ, T ≠ algebraMap ℂ (H →L[ℂ] H) c) →
  adjoint T * T - T * adjoint T = D.comp (adjoint D) →
  Summable (fun i => (⟪e i,(adjoint T * T - T * adjoint T) (e i)⟫_ℂ).re) →
  (∀ (a : ℂ) (r : ℝ), 0 < r → r ≤ 1 → ∃ z : ℝ,
    Tendsto (sectionDet b (J T D a r)) atTop (𝓝 z) ∧ z ≤ 1 + Λ / r^2) →
  ∃ v y : H, v ≠ 0 ∧ y ≠ 0 ∧ ∀ S : H →L[ℂ] H, S * T = T * S → ⟪S v,y⟫_ℂ = 0

open Hyponormal

theorem theorem11 (T : H →L[ℂ] H) : invariant T := by
  intro hi ht
  obtain ⟨M,hc,hb,hp,hinv⟩ := Hyponormal.theorem_1_1 hi (T := T) ht
  refine ⟨M,hc,?_,?_,hinv⟩
  · by_contra h
    apply hb
    apply le_antisymm _ bot_le
    intro x hx
    have hz : x = 0 := by
      by_contra hx0
      exact h ⟨x,hx,hx0⟩
    exact hz.symm ▸ (⊥ : Submodule ℂ H).zero_mem
  · by_contra h
    apply hp
    apply Submodule.eq_top_iff'.mpr
    intro y
    by_contra hy
    exact h ⟨y,hy⟩

theorem theorem12 (T : H →L[ℂ] H) : hyper T := by
  intro hi ht hc
  obtain ⟨v,y,hv,hy,h⟩ := Paper.orthogonal_vectors hi T ((Dictionary.order_bridge T).mp ht) hc
  refine ⟨v,y,hv,hy,fun S hs => h S (ContinuousLinearMap.ext hs),
    (orbit T v).topologicalClosure, rfl, Submodule.isClosed_topologicalClosure _,
    (orbit T v).le_topologicalClosure (self_mem_orbit T v), ?_, ?_⟩
  · have hclosed : IsClosed {x : H | ⟪x,y⟫_ℂ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : (orbit T v : Set H) ⊆ {x : H | ⟪x,y⟫_ℂ = 0} := by
      rintro _ ⟨S,hS,rfl⟩
      exact h S hS
    intro hmem
    exact hy (inner_self_eq_zero.mp (closure_minimal hsub hclosed hmem))
  · exact fun _ hS => orbit_closure_invariant hS v

theorem J_eq (T : H →L[ℂ] H) (D : K →L[ℂ] H) (a : ℂ) {r : ℝ} (hr : 0 < r) :
    J T D a r = Correction.J (A T a) D hr := by
  have h : A T a * adjoint (A T a) + r^2 • (1 : H →L[ℂ] H) =
      Correction.normalOp (adjoint (A T a)) r := by
    unfold Correction.normalOp
    rw [adjoint_adjoint]
    rfl
  change 1 + (adjoint D).comp ((Ring.inverse
    (A T a * adjoint (A T a) + r^2 • (1 : H →L[ℂ] H))).comp D) = _
  rw [h]
  have hR : Ring.inverse (Correction.normalOp (adjoint (A T a)) r) =
      Correction.resolvent (adjoint (A T a)) hr :=
    Ring.inverse_unit (Correction.normalUnit (adjoint (A T a)) hr)
  rw [hR]
  rfl

theorem theorem21 {ι κ : Type*} (T : H →L[ℂ] H) (D : K →L[ℂ] H)
    (e : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ K) (Λ : ℝ) :
    criterion T D e b Λ := by
  intro ht hn hd hs hg
  apply Paper.determinant_criterion ((Dictionary.order_bridge T).mp ht) hn hd e b hs Λ
  intro a r hr h1
  have h := hg a r hr h1
  rw [J_eq T D a hr] at h
  exact h

end Review
