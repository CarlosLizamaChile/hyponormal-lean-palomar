module

public import Hyponormal.FrameLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section


/-! # The Fredholm determinant by finite sections

For A ≥ I the least upper bound of the finite compression determinants
is characterized by the usual limit along finite subsets of an arbitrary
Hilbert basis. More generally the same result holds for increasing nets
of finite-dimensional subspaces with dense union. No countability
hypothesis on the space or choice of ultrafilter is needed.
-/

noncomputable section
open Filter Topology
namespace Hyponormal.Frames
open FormDet ContinuousLinearMap
universe u
variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {J : Type*} {l : Filter J} {f : J → Frame K} {ι : Type*}

/-- Finite subset of a Hilbert basis, reindexed in the small universe. -/
def basisFrame (b : HilbertBasis ι ℂ K) (s : Finset ι) : Frame K where
  ι := Fin s.card
  v := fun i => b (s.equivFin.symm i).val
  orth := b.orthonormal.comp (Subtype.val ∘ s.equivFin.symm)
    (Subtype.val_injective.comp s.equivFin.symm.injective)

/-- The Fredholm limit under orthogonal compression onto the finite
subsets of each Hilbert basis. -/
def FredholmLimit (A : K →L[ℂ] K) (t : ℝ) : Prop :=
  ∀ {α : Type u} (b : HilbertBasis α ℂ K),
    Tendsto (fun s : Finset α => (compression A (basisFrame b s).v).det.re) atTop (𝓝 t)

private lemma dense_basis (b : HilbertBasis ι ℂ K) :
    Dense {x : K | ∀ᶠ s : Finset ι in atTop,
      x ∈ Submodule.span ℂ (Set.range (basisFrame b s).v)} := by
  apply Dense.mono _ (Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span)
  intro x hx
  change ∀ᶠ s : Finset ι in atTop, x ∈ Submodule.span ℂ (Set.range (basisFrame b s).v)
  change x ∈ Submodule.span ℂ (Set.range b) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    let j : ↥s := ⟨i,Finset.singleton_subset_iff.mp hs⟩
    refine Submodule.subset_span ⟨s.equivFin j,?_⟩
    change b (s.equivFin.symm (s.equivFin j)).val = b i
    rw [Equiv.symm_apply_apply]
  | zero => exact Eventually.of_forall fun _ => Submodule.zero_mem _
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy] with s hxs hys
    exact Submodule.add_mem _ hxs hys
  | smul c x _ hx =>
    filter_upwards [hx] with s hxs
    exact Submodule.smul_mem _ c hxs

variable [CompleteSpace K] {A : K →L[ℂ] K} {t : ℝ}
  {m : Type} [Fintype m] [DecidableEq m]

private lemma continuous_ratio (A : K →L[ℂ] K) :
    Continuous (fun g : m → K => ratio A 1 g) := by
  have h (B : K →L[ℂ] K) : Continuous (fun g : m → K => (G B g).det.re) := by
    have hc : Continuous (fun g : m → K => G B g) := by
      apply continuous_matrix
      intro i j
      simp only [G,Matrix.add_apply,Matrix.of_apply]
      exact continuous_const.add ((continuous_apply i).inner
        (B.continuous.comp (continuous_apply j)))
    exact Complex.continuous_re.comp hc.matrix_det
  exact (h A).div (h 1) (fun g => (det_pos isPositive_one g).ne')

private lemma ratio_le_frame (ha : (A-1).IsPositive) (b : Frame K) (g : m → K)
    (hg : ∀ i, g i ∈ Submodule.span ℂ (Set.range b.v)) :
    ratio A 1 g ≤ (compression A b.v).det.re := by
  choose w hw using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hg i)
  let V : Matrix b.ι m ℂ := Matrix.of (fun i j => w j i)
  have he : ∀ j, ∑ i, V i j • b.v i = g j := hw
  refine (div_le_iff₀ (det_pos isPositive_one g)).mpr ?_
  rw [expand A b.v V g he, expand 1 b.v V g he, compression_one b.orth, Matrix.mul_one]
  exact regularized_bound (compression_pos ha b.orth) (compression_ge_one ha b.orth) V

private lemma eventual_gt
    (hd : Dense {x : K | ∀ᶠ j in l, x ∈ Submodule.span ℂ (Set.range (f j).v)})
    (ha : (A-1).IsPositive) {r : ℝ} (hr : r ∉ upperBounds (sections A)) :
    ∀ᶠ j in l, r < (compression A (f j).v).det.re := by
  rw [upper_iff ha,mem_upperBounds] at hr
  push Not at hr
  obtain ⟨_,⟨n,fn',dn,g,rfl⟩,hg⟩ := hr
  let S := {x : K | ∀ᶠ j in l, x ∈ Submodule.span ℂ (Set.range (f j).v)}
  have hd' : Dense (Set.univ.pi (fun _ : n => S)) := dense_pi _ (fun _ _ => hd)
  have ho : IsOpen {h : n → K | r < ratio A 1 h} :=
    isOpen_lt continuous_const (continuous_ratio A)
  obtain ⟨h,hh,hh'⟩ := hd'.exists_mem_open ho ⟨g,hg⟩
  have hp : ∀ᶠ j in l, ∀ i, h i ∈ Submodule.span ℂ (Set.range (f j).v) :=
    eventually_all.mpr fun i => hh i (Set.mem_univ i)
  filter_upwards [hp] with j hj
  exact lt_of_lt_of_le hh' (ratio_le_frame ha (f j) h hj)

/-- A dense set of vectors eventually belongs to the compressing spaces.
Convergence along this filter is equivalent to the least upper bound
property, including the implication that the sections are bounded. -/
theorem tendsto_dense_iff [l.NeBot]
    (hd : Dense {x : K | ∀ᶠ j in l, x ∈ Submodule.span ℂ (Set.range (f j).v)})
    (ha : (A-1).IsPositive) :
    Tendsto (fun j => (compression A (f j).v).det.re) l (𝓝 t) ↔ IsLUB (sections A) t := by
  constructor
  · intro h
    constructor
    · intro x hx
      by_contra! htx
      obtain ⟨r,htr,hrx⟩ := exists_between htx
      have he := eventual_gt hd ha (r := r) (fun hu => not_le_of_gt hrx (hu hx))
      obtain ⟨j,hj,hj'⟩ := (he.and (h.eventually_lt_const htr)).exists
      exact not_le_of_gt hj hj'.le
    · intro y hy
      exact le_of_tendsto h (Eventually.of_forall fun j => hy (section_mem A (f j).orth))
  · intro h
    refine tendsto_order.mpr ⟨fun r hr => eventual_gt hd ha (fun hu => not_le_of_gt hr (h.2 hu)),?_⟩
    intro r hr
    exact Eventually.of_forall fun j => (h.1 (section_mem A (f j).orth)).trans_lt hr

theorem tendsto_dense [l.NeBot]
    (hd : Dense {x : K | ∀ᶠ j in l, x ∈ Submodule.span ℂ (Set.range (f j).v)})
    (ha : (A-1).IsPositive) (hb : BddAbove (sections A)) :
    Tendsto (fun j => (compression A (f j).v).det.re) l (𝓝 (FormDet.det A)) :=
  (tendsto_dense_iff hd ha).mpr (det_lub hb)

/-- The finite-dimensional subspaces need only be nested with dense union. -/
theorem tendsto_increasing [Preorder J] [(atTop : Filter J).NeBot]
    (hm : Monotone (fun j => Submodule.span ℂ (Set.range (f j).v)))
    (hd : Dense (⋃ j, (Submodule.span ℂ (Set.range (f j).v) : Set K)))
    (ha : (A-1).IsPositive) (hb : BddAbove (sections A)) :
    Tendsto (fun j => (compression A (f j).v).det.re) atTop (𝓝 (FormDet.det A)) := by
  refine tendsto_dense (Dense.mono ?_ hd) ha hb
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact (eventually_ge_atTop i).mono fun _ h => hm h hi

theorem tendsto_basis (b : HilbertBasis ι ℂ K)
    (ha : (A-1).IsPositive) (hb : BddAbove (sections A)) :
    Tendsto (fun s : Finset ι => (compression A (basisFrame b s).v).det.re)
      atTop (𝓝 (FormDet.det A)) :=
  tendsto_dense (dense_basis b) ha hb

theorem fredholm_iff (ha : (A-1).IsPositive) :
    FredholmLimit A t ↔ IsLUB (sections A) t := by
  constructor
  · intro h
    obtain ⟨_,b,_⟩ := exists_hilbertBasis ℂ K
    exact (tendsto_dense_iff (dense_basis b) ha).mp (h b)
  · exact fun h _ b => (tendsto_dense_iff (dense_basis b) ha).mpr h

theorem fredholm_limit (ha : (A-1).IsPositive) (hb : BddAbove (sections A)) :
    FredholmLimit A (FormDet.det A) :=
  (fredholm_iff ha).mpr (det_lub hb)

end Hyponormal.Frames
