module

public import Hyponormal.Orbits

@[expose] public section

open scoped InnerProductSpace ComplexConjugate NNReal
open Set Metric ContinuousLinearMap
noncomputable section
namespace Hyponormal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => (H →L[ℂ] H)

open Polynomial
/-! Section 2: algebraic compression, using finite subsets of the
rational orbit instead of choosing an enumeration. -/

def rationalOrbit (T : Op) (v : H) : Set H := {x | ∃ p q : Polynomial ℂ, ∃ B : Op,
    B * aeval T q = 1 ∧ aeval T q * B = 1 ∧ aeval T p (B v) = x}

def krylov (T : Op) (y : H) (n : ℕ) : Submodule ℂ H :=
  Submodule.span ℂ ((fun k : ℕ => (T ^ k) y) '' (Set.Iic n))

theorem krylov_finite (T : Op) (y : H) (n : ℕ) :
    FiniteDimensional ℂ (krylov T y n) :=
  FiniteDimensional.span_of_finite ℂ ((Set.finite_Iic n).image _)

theorem krylov_mono (T : Op) (y : H) {m n : ℕ} (h : m ≤ n) :
    krylov T y m ≤ krylov T y n :=
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h))

theorem poly_mem_krylov (T : Op) (y : H) (p : Polynomial ℂ) :
    aeval T p y ∈ krylov T y p.natDegree := by
  rw [aeval_eq_sum_range, sum_apply]
  apply Submodule.sum_mem
  intro i hi
  rw [smul_apply]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), rfl⟩

theorem krylov_boundary (T : Op) (y : H) (n : ℕ) :
    ∀ x ∈ krylov T y n, T x ∈ krylov T y n ⊔ Submodule.span ℂ {(T ^ (n+1)) y} := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨k,hk,rfl⟩ := hw
    change k ≤ n at hk
    rw [← mul_apply_eq_comp, ← pow_succ']
    rcases hk.eq_or_lt with rfl | hlt
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨k+1, hlt, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul a w _ hw => rw [map_smul]; exact Submodule.smul_mem _ _ hw

theorem commute_inverse_eval {T B : Op} (q : Polynomial ℂ)
    (hl : B * aeval T q = 1) (hr : aeval T q * B = 1) (d : Polynomial ℂ) :
    B * aeval T d = aeval T d * B := by
  calc
    _ = B * aeval T d * (aeval T q * B) := by rw [hr,mul_one]
    _ = B * (aeval T d * aeval T q) * B := by simp only [mul_assoc]
    _ = B * (aeval T q * aeval T d) * B := by rw [← map_mul, mul_comm d, map_mul]
    _ = aeval T d * B := by rw [← mul_assoc,hl,one_mul]

/-- A common denominator for any finite part of a rational orbit. -/
theorem clear_denominators (T : Op) (v : H) {s : Set H} (hs : s.Finite)
    (h : s ⊆ rationalOrbit T v) :
    ∃ (y : H) (d : Polynomial ℂ), aeval T d y = v ∧
      ∀ x ∈ s, ∃ p : Polynomial ℂ, aeval T p y = x := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨v,1, by simp, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨p,q,B,hl,hr,hp⟩ := h (Set.mem_insert a s)
    obtain ⟨y,d,hd,hy⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) h)
    have hq : aeval T q (B y) = y := by rw [← mul_apply_eq_comp, hr, one_apply_eq_self]
    refine ⟨B y,d*q,by rw [map_mul, mul_apply_eq_comp, hq, hd], ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxs
    · refine ⟨p*d,?_⟩
      rw [map_mul, mul_apply_eq_comp, ← mul_apply_eq_comp (aeval T d), ← commute_inverse_eval q hl hr,
        mul_apply_eq_comp B, hd, hp]
    · obtain ⟨p',hp'⟩ := hy x hxs
      exact ⟨p'*q,by rw [map_mul, mul_apply_eq_comp, hq, hp']⟩

theorem contain_in_krylov (T : Op) (y : H) {s : Set H} (hs : s.Finite)
    (h : ∀ x ∈ s, ∃ p : Polynomial ℂ, aeval T p y = x) :
    ∃ n, s ⊆ (krylov T y n : Set H) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,Set.empty_subset _⟩
  | @insert a s _ _ ih =>
    obtain ⟨p,hp⟩ := h a (Set.mem_insert a s)
    obtain ⟨n,hn⟩ := ih (fun x hx => h x (Set.mem_insert_of_mem _ hx))
    refine ⟨max n p.natDegree, Set.insert_subset ?_ ?_⟩
    · rw [← hp]
      exact krylov_mono T y (le_max_right _ _) (poly_mem_krylov T y p)
    · exact fun x hx => krylov_mono T y (le_max_left n _) (hn hx)

/-- The one-dimensional boundary conclusion of the compression argument. -/
theorem rational_compression {T : Op} (ht : RationallyCyclic T) :
    ∃ s : Set H, Dense s ∧ ∀ u : Set H, u.Finite → u ⊆ s →
    ∃ (E : Submodule ℂ H) (e : H), FiniteDimensional ℂ E ∧ u ⊆ (E : Set H) ∧
      ∀ x ∈ E, T x ∈ E ⊔ Submodule.span ℂ {e} := by
  obtain ⟨v,hv⟩ := ht
  refine ⟨rationalOrbit T v,hv,?_⟩
  intro u hu hsub
  obtain ⟨y,_,_,hy⟩ := clear_denominators T v hu hsub
  obtain ⟨n,hn⟩ := contain_in_krylov T y hu hy
  exact ⟨krylov T y n,(T^(n+1)) y,krylov_finite T y n,hn,krylov_boundary T y n⟩
end Hyponormal
