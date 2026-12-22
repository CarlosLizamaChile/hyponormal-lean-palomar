module

public import Hyponormal.MajorLimit
public import Hyponormal.HeatBridge
public import Hyponormal.Cutoff

@[expose] public section

open Filter Topology ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace InnerProduct
noncomputable section
namespace Hyponormal.Wave
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
variable {F : ℂ → (H →L[ℂ] H)} {f : ℂ → ℂ}

open HeatSquare HeatProduct HeatBridge
open scoped ComplexConjugate

theorem major_step (hm : Major F f) (T D : Op) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) :
    Major (fun a => step (A T a) D u t * F a)
      (fun a => ((Real.exp (-(t*u) * ‖a‖^2) : ℝ) : ℂ) * f a) := by
  have h0 := hm.contraction _ (semigroup_bound (adjoint D) (t*(u/2)) (by positivity))
  have h1 := heat_major h0 (imPart (-T)) (im_selfadj _) ⟨0,-2⟩ (t*(u/4)) (by positivity)
  have h2 := heat_major h1 (rePart (-T)) (re_selfadj _) ⟨-2,0⟩ (t*(u/4)) (by positivity)
  have h3 (a : ℂ) :
      Real.exp (-(t*(u/4)) * (-2*a.re)^2) * Real.exp (-(t*(u/4)) * (-2*a.im)^2)
       = Real.exp (-(t*u) * ‖a‖^2) := by
    rw [← Real.exp_add, Complex.sq_norm,Complex.normSq_apply]
    congr 1
    ring
  simp only [coord,zero_mul,zero_add,add_zero,← mul_assoc,← Complex.ofReal_mul,h3] at h2
  simpa only [step, re_shift, im_shift] using h2

theorem major_product (T D : Op) {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (n : ℕ) :
    Major (fun a => step (A T a) D u t ^ n)
      (fun a => ((Real.exp (-((n:ℝ)*t*u) * ‖a‖^2) : ℝ) : ℂ)) := by
  induction n with
  | zero => simpa using (major_one (H := H))
  | succ n ih =>
    have h := major_step ih T D hu ht
    have he (z : ℂ) : -(t*u) * ‖z‖^2 + -((n:ℝ)*t*u) * ‖z‖^2 =
        -(((n:ℝ)+1)*t*u) * ‖z‖^2 := by ring
    simp only [← Complex.ofReal_mul,← Real.exp_add,he] at h
    simpa only [pow_succ',Nat.cast_succ] using h

theorem weighted (T D : Op) : HeatBridge.Weighted T D := by
  intro u hu τ ht n
  have hc := (major_product T D hu (show 0 < ((n:ℝ)+1)⁻¹ by positivity) (n+1)).dom ht 0
  have he (z : ℂ) : weight τ 0 z = ((Real.exp (-τ * ‖z‖^2) : ℝ) : ℂ) := by
    simp [weight,Complex.ofReal_exp]
  have eq (z : ℂ) : -τ * ‖z‖^2 + -u * ‖z‖^2 = -(u+τ) * ‖z‖^2 := by ring
  simp only [he,Nat.cast_succ,mul_inv_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity),one_mul,
    Complex.coe_smul,← Complex.ofReal_mul,← Real.exp_add,eq,integral_complex_ofReal,
    mass (add_pos hu ht),Complex.ofReal_re] at hc
  exact hc

/-- First bound in Lemma 3.2, including integrability on the full plane. -/
theorem heat_bound {T : H →L[ℂ] H} (ht : IsHyponormal T) : HeatSquare.HeatBound T := by
  obtain ⟨D,hc,_⟩ := commutator_factor ht
  exact HeatBridge.heat T D hc (weighted T D)

/-- Second bound, for all positive radii and every restricted area measure. -/
theorem lemma_3_2 {T : H →L[ℂ] H} (ht : IsHyponormal T) {s : ℝ} (hs : 0 < s) :
    HeatSquare.HeatBound T ∧ Average.SquareBound Gaussian.area (A T) hs ∧
      ∀ E : Set ℂ, Average.SquareBound (Gaussian.area.restrict E) (A T) hs :=
  ⟨heat_bound ht,HeatSquare.planar T hs (heat_bound ht)⟩

theorem planar_bound {T : H →L[ℂ] H} (ht : IsHyponormal T) : Cutoff.PlanarBound T :=
  fun n => (lemma_3_2 ht (Selection.Stopping.rad_pos n)).2.1
end Hyponormal.Wave
