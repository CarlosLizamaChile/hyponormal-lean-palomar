module

public import Hyponormal.Layers
public import Hyponormal.BoxGrid
public import Hyponormal.TileTree

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Hyponormal.Tiles
open Selection Selection.Stopping
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {ξ : H} {E : Set ℂ} {N : ℕ}


omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem root_exists (hξ : ξ ≠ 0) (hp : 0 < Gaussian.area E) (N : ℕ) :
    ∃ a : Node E N, 0 < (a.box.μ E).real univ ∧
      8 * rad 70 * ((128*128 : ℕ) : ℝ) * a.box.side < ‖ξ‖ := by
  have hlim : Tendsto rad atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h := hlim.const_mul (8 * rad 70 * ((128*128 : ℕ) : ℝ))
  rw [mul_zero] at h
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop N).and
    (h.eventually (gt_mem_nhds (norm_pos_iff.mpr hξ)))).exists
  obtain ⟨b,hb,hpos⟩ := Box.exists_pos hp n
  have he : (b.part E).Nonempty := by
    by_contra h'
    rw [Box.μ, ScalarDefect.Cells.μ, Set.not_nonempty_iff_eq_empty.mp h',
      Measure.restrict_empty, smul_zero] at hpos
    simp at hpos
  obtain ⟨z,hz⟩ := he
  refine ⟨⟨b,n,z,hb.symm ▸ hn,fun _ => hz⟩,hpos,?_⟩
  change 8 * rad 70 * ((128*128 : ℕ) : ℝ) * rad b.n < ‖ξ‖
  rw [hb]
  exact hs

set_option maxHeartbeats 1000000 in
theorem scheme (ht : Transitive T) (h0 : commutator T ≠ 0) (hξ : ξ ≠ 0)
    (hE : IsCompact E) (hp : 0 < Gaussian.area E) (hs : Plane.Slow T ξ E N (1/1000)) :
    Nonempty (LocalTree.Scheme T ξ E N) := by
  obtain ⟨a,ha,hsz⟩ := root_exists hξ hp N
  let L : ∀ p : Node E N, Layer T ξ p := fun p => Classical.choice (layers_exist ht h0 hE hs p)
  obtain ⟨g⟩ := grid_exists Node.box (fun p => (L p).d) (fun p => (L p).label)
    (fun p => (L p).sub)
  refine ⟨{
    Q := Node E N
    M := 128*128
    grid := g.g
    tree := tree a L g
    root := a
    index := fun p => p.box.n
    S := fun p => p.box.part E
    c := fun p => p.box.c
    budget := by norm_num
    small := hsz
    start := rfl
    first := fun _ h => h
    parent := fun _ _ h => h
    pos := ha
    cap := fun p => p.box.cap E
    normalization := fun p => p.box.normalization
    measurable := fun p => p.box.measurable_part hE.measurableSet
    subset := fun _ _ hz => hz.2
    inactive := fun _ h => Set.not_nonempty_iff_eq_empty.mp h
    side := fun _ => rfl
    tail := fun p => p.tail
    diam := fun p z hz => p.box.diameter hz.1 (p.own ⟨z,hz⟩).1
    stop := scalar_stops a L g
    retain := fun _ p _ k hk z hz =>
      ⟨⟨(tile_step L g p k hk).sub hz.1,hz.2⟩,(tile_step L g p k hk).keep z hz⟩
    partition := g.partition (fun p => p.box.μ E) (fun p => (L p).partition)
    }⟩

theorem squares (ht : Transitive T) (h0 : commutator T ≠ 0) (hξ : ξ ≠ 0) :
    Reduction.Squares T ξ :=
  fun _ _ hE _ hp hs => scheme ht h0 hξ hE hp hs

end Hyponormal.Tiles
