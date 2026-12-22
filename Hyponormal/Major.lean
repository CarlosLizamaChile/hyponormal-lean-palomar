module

public import Hyponormal.Frequency

@[expose] public section

open Filter Topology ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace InnerProduct
noncomputable section
namespace Hyponormal.Wave
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable {F : ℂ → Op} {f : ℂ → ℂ}

def coord (r z : ℂ) : ℝ := r.re*z.re + r.im*z.im

def halfSum (x t : ℝ) : ℂ :=
  ((2:ℂ)⁻¹) * (Complex.exp (-((t:ℂ)*Complex.I)*x) + Complex.exp (((t:ℂ)*Complex.I)*x))

/-- Domination of every modulated Gaussian integral by a scalar integral.
This order is preserved under left multiplication by the shifted cosines
compared with their scalar counterparts. -/
structure Major (F : ℂ → Op) (f : ℂ → ℂ) : Prop where
  cont : Continuous F
  scalar : Continuous f
  bound : ∀ z, ‖F z‖ ≤ 1
  sbound : ∀ z, ‖f z‖ ≤ 1
  dom : ∀ {τ : ℝ}, 0 < τ → ∀ p : ℂ,
    ‖∫ z, weight τ p z • F z ∂Gaussian.area‖ ≤
      (∫ z, weight τ p z * f z ∂Gaussian.area).re

end Hyponormal.Wave
