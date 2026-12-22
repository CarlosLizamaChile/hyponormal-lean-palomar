module

public import Hyponormal.Frames

@[expose] public section


/-! # Cofinal orthonormal frames

Finite subsets generate a full ultrafilter even on a nonseparable space.
Every finite family eventually has coordinates in the chosen frame. Its
regularized ratio therefore gives an eventual lower bound for the
ordinary compression determinant.
-/

noncomputable section
open Filter Topology
namespace Hyponormal.Frames
open FormDet ContinuousLinearMap

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private lemma covering (s : Finset K) :
    ∃ b : Frame K, ∀ x ∈ s, x ∈ Submodule.span ℂ (Set.range b.v) := by
  let E := Submodule.span ℂ (s : Set K)
  let : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  let u := stdOrthonormalBasis ℂ E
  let v := fun i => (u i : K)
  have ho : Orthonormal ℂ v := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact orthonormal_iff_ite.mp u.orthonormal i j
  refine ⟨{ ι := Fin (Module.finrank ℂ E), v := v, orth := ho },?_⟩
  intro x hx
  let y : E := ⟨x,Submodule.subset_span hx⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun i => u.repr y i,?_⟩
  have h := congrArg (fun z : E => (z : K)) (u.sum_repr y)
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h
  exact h

theorem exists_full (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : ∃ f : Ultrafilter (Frame K), Full f := by
  choose b hb using (covering (K := K))
  refine ⟨Ultrafilter.of (Filter.map b atTop),fun x => ?_⟩
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  rw [eventually_map]
  filter_upwards [eventually_ge_atTop ({x} : Finset K)] with s hs
  exact hb s x (Finset.singleton_subset_iff.mp hs)

variable [CompleteSpace K] {f : Ultrafilter (Frame K)} {A : K →L[ℂ] K}

private lemma eventual_ratio_le (hf : Full f) (ha : (A-1).IsPositive)
    {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → K) :
    ∀ᶠ b : Frame K in (f : Filter (Frame K)),
      ratio A 1 g ≤ (compression A b.v).det.re := by
  have h : ∀ᶠ b : Frame K in (f : Filter (Frame K)),
      ∀ j, g j ∈ Submodule.span ℂ (Set.range b.v) :=
    eventually_all.mpr fun j => hf (g j)
  filter_upwards [h] with b hb
  choose w hw using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hb j)
  let V : Matrix b.ι ι ℂ := Matrix.of (fun i j => w j i)
  have he : ∀ j, ∑ i, V i j • b.v i = g j := hw
  refine (div_le_iff₀ (det_pos isPositive_one g)).mpr ?_
  rw [expand A b.v V g he, expand 1 b.v V g he, compression_one b.orth, Matrix.mul_one]
  exact regularized_bound (compression_pos ha b.orth) (compression_ge_one ha b.orth) V

theorem tendsto_det (hf : Full f) (ha : (A - 1).IsPositive)
    (hb : BddAbove (sections A)) :
    Tendsto (fun b : Frame K => (compression A b.v).det.re)
      (f : Filter (Frame K)) (𝓝 (FormDet.det A)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro r hr
    obtain ⟨_,⟨ι,fi,di,g,rfl⟩,hg,_⟩ :=
      ((sections_iff ha).mp (det_lub hb)).exists_between hr
    exact (eventual_ratio_le hf ha g).mono fun _ h => hg.trans_le h
  · intro r hr
    exact Eventually.of_forall fun b => ((det_lub hb).1 (section_mem A b.orth)).trans_lt hr

end Hyponormal.Frames
