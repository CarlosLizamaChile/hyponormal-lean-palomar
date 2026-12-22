module

public import Hyponormal.FormDet
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct ComplexConjugate
namespace Hyponormal.Frames
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Frame (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  ι : Type
  [fi : Fintype ι]
  [di : DecidableEq ι]
  v : ι → K
  orth : Orthonormal ℂ v

attribute [instance] Frame.fi Frame.di

def Full (f : Ultrafilter (Frame K)) : Prop :=
  ∀ x : K, ∀ᶠ b : Frame K in (f : Filter (Frame K)), x ∈ Submodule.span ℂ (Set.range b.v)

def cov (D : K →L[ℂ] H) (b : Frame K) : H →L[ℂ] H :=
  ∑ i, (innerSL ℂ (D (b.v i))).smulRight (D (b.v i))

omit [CompleteSpace K] [CompleteSpace H] in
theorem cov_apply (D : K →L[ℂ] H) (b : Frame K) (x : H) :
    cov D b x = ∑ i, ⟪D (b.v i),x⟫_ℂ • D (b.v i) := by
  rw [cov,sum_apply]
  rfl

def sumTr (D : K →L[ℂ] H) (b : Frame K) (X : H →L[ℂ] H) :=
  ∑ i, (⟪D (b.v i), X (D (b.v i))⟫_ℂ).re

end Hyponormal.Frames
