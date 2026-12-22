module

public import Hyponormal.Factor
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section


/-! # The canonical factor of a positive operator

The square root maps H into the closure of the range of C. Its restriction
to this closed subspace is injective even when the range of C is not closed.
-/

noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace
namespace Hyponormal.Canonical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)

def space (C : Op) : Submodule ℂ H := (LinearMap.range C.toLinearMap).topologicalClosure

instance (C : Op) : CompleteSpace (space C) :=
  (LinearMap.range C.toLinearMap).isClosed_topologicalClosure.isComplete.completeSpace_coe

def root (C : Op) : Op := CFC.sqrt C

def D (C : Op) : space C →L[ℂ] H := (root C).comp (space C).subtypeL

theorem root_positive (C : Op) : (root C).IsPositive :=
  nonneg_iff_isPositive.mp (CFC.sqrt_nonneg C)

lemma adjoint_root (C : Op) : adjoint (root C) = root C := (root_positive C).isSelfAdjoint

lemma root_inner (C : Op) (x y : H) : ⟪x,root C y⟫_ℂ = ⟪root C x,y⟫_ℂ := by
  simpa only [adjoint_root] using adjoint_inner_right (root C) x y

variable {C : H →L[ℂ] H}

lemma square (hC : C.IsPositive) (x : H) : root C (root C x) = C x :=
  DFunLike.congr_fun (CFC.sqrt_mul_sqrt_self C hC.nonneg) x

theorem root_mem (hC : C.IsPositive) (x : H) : root C x ∈ space C := by
  rw [space,← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
  intro y hy
  have h := ((LinearMap.range C.toLinearMap).mem_orthogonal y).mp hy (C y) ⟨y,rfl⟩
  rw [← square hC y,← root_inner] at h
  rw [root_inner,(inner_self_eq_zero (𝕜 := ℂ)).mp h,inner_zero_left]

lemma adjoint_apply (hC : C.IsPositive) (x : H) :
    (adjoint (D C) x : H) = root C x := by
  rw [D,adjoint_comp,Submodule.adjoint_subtypeL,adjoint_root,comp_apply]
  exact congrArg (fun z : space C => (z : H))
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨root C x,root_mem hC x⟩ : space C))

theorem factor (hC : C.IsPositive) : C = (D C).comp (adjoint (D C)) := by
  ext x
  change C x = root C (adjoint (D C) x)
  rw [adjoint_apply hC,square hC]

theorem injective (hC : C.IsPositive) : Function.Injective (D C) := by
  apply (injective_iff_map_eq_zero (D C)).mpr
  intro x hx
  change root C x = 0 at hx
  have ho : (x : H) ∈ (LinearMap.range C.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y,rfl⟩
    change ⟪C y,(x : H)⟫_ℂ = 0
    rw [← square hC y,← root_inner,hx,inner_zero_right]
  have he : (x : H) ∈ (LinearMap.range C.toLinearMap)ᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact x.property
  rw [Submodule.mem_orthogonal] at he
  exact Subtype.ext ((inner_self_eq_zero (𝕜 := ℂ)).mp (he x ho))

end Hyponormal.Canonical
