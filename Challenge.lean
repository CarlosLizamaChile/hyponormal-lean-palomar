module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section


/-! Review targets. This file depends only on Mathlib. It can be read and
compiled before any of the proof modules. All spaces are complex Hilbert
spaces of arbitrary universe. No separability instance occurs. -/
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

theorem theorem11 (T : H →L[ℂ] H) : invariant T := by sorry

theorem theorem12 (T : H →L[ℂ] H) : hyper T := by sorry

theorem theorem21 {ι κ : Type*} (T : H →L[ℂ] H) (D : K →L[ℂ] H)
    (e : HilbertBasis ι ℂ H) (b : HilbertBasis κ ℂ K) (Λ : ℝ) :
    criterion T D e b Λ := by sorry

end Review
