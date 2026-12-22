module

public import Hyponormal.Galerkin
public import Hyponormal.FormDet

@[expose] public section


noncomputable section
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap Filter Topology
namespace Hyponormal.CutOrder
open Correction FormDet
attribute [local instance] InnerProductSpace.complexToReal
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-!
# Lemma 2.2. Galerkin order and convergence of the determinant

The inverse compressed to E is dominated by the full inverse. The proof
uses the variational inequality with the Galerkin solution as a trial
vector. This gives the upper estimate for the supremum over finite
orthonormal sections. Strong convergence on a single, fixed finite section
then gives the matching lower estimate. No monotonicity of the net is needed.
-/

variable (E : Submodule ℂ H) [FiniteDimensional ℂ E]
  (P : H →L[ℂ] H) (D : K →L[ℂ] H) {r : ℝ}

def W (hr : 0 < r) : K →L[ℂ] K :=
  1 + (adjoint D).comp ((Galerkin.R E (adjoint P) hr).comp D)

lemma W_apply (hr : 0 < r) (x : K) :
    W E P D hr x = x + adjoint D (Galerkin.R E (adjoint P) hr (D x)) := rfl

/-- Orthogonality of the Galerkin residual against the trial space. -/
lemma equation (hr : 0 < r) (x : H) (v : H) (hv : v ∈ E) :
    ⟪x,v⟫_ℂ = ⟪normalOp P r (Galerkin.R E P hr x),v⟫_ℂ := by
  have h (y : H) : ⟪y,v⟫_ℂ = ⟪(E.orthogonalProjectionOnto y : H),v⟫_ℂ := by
    have he := E.starProjection_inner_eq_zero y v hv
    rwa [inner_sub_left, sub_eq_zero] at he
  have he : E.orthogonalProjectionOnto (normalOp P r (Galerkin.R E P hr x)) =
      E.orthogonalProjectionOnto x := (Galerkin.cutEquiv E P hr).apply_symm_apply _
  rw [h x, h (normalOp P r _), he]

lemma gal_inner (hr : 0 < r) (x : H) :
    ⟪Galerkin.R E P hr x,x⟫_ℂ = (energy P r (Galerkin.R E P hr x) : ℂ) := by
  have hv : Galerkin.R E P hr x ∈ E :=
    ((Galerkin.cutEquiv E P hr).symm (E.orthogonalProjectionOnto x)).property
  rw [← inner_conj_symm, equation E P hr x _ hv, inner_conj_symm,
    normalOp_apply, inner_add_right, adjoint_inner_right, ← Complex.coe_smul (r^2) _,
    inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, energy]
  simp [Complex.ofReal_pow]

lemma energy_mono (hr : 0 < r) (x : H) :
    energy P r (Galerkin.R E P hr x) ≤ energy P r (Correction.resolvent P hr x) := by
  have h := res_variational P hr x (Galerkin.R E P hr x)
  rw [real_inner_comm, real_inner_eq_re_inner ℂ, gal_inner] at h
  change 2 * energy P r (Galerkin.R E P hr x) - energy P r (Galerkin.R E P hr x) ≤ _ at h
  linarith only [h]

lemma W_inner (hr : 0 < r) (x : K) :
    ⟪W E P D hr x,x⟫_ℂ =
      (‖x‖^2 + energy (adjoint P) r (Galerkin.R E (adjoint P) hr (D x)) : ℝ) := by
  rw [W_apply, inner_add_left, adjoint_inner_left, gal_inner, inner_self_eq_norm_sq_to_K]
  simp

theorem W_ge_one (hr : 0 < r) : (W E P D hr - 1).IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  have hx : ⟪x,x⟫_ℂ = (↑(‖x‖^2) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K x
  rw [sub_apply, one_apply_eq_self, inner_sub_left,
    W_inner, hx, ← Complex.ofReal_sub, add_sub_cancel_left]
  exact ⟨rfl, show 0 ≤ energy (adjoint P) r (Galerkin.R E (adjoint P) hr (D x)) from
    by unfold energy; positivity⟩

theorem J_ge_W (hr : 0 < r) : (J P D hr - W E P D hr).IsPositive := by
  rw [isPositive_iff_complex]
  intro x
  rw [sub_apply, inner_sub_left, J_inner, W_inner,
    ← Complex.ofReal_sub, add_sub_add_left_eq_sub]
  exact ⟨rfl, sub_nonneg.mpr (energy_mono E (adjoint P) hr (D x))⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem compression_le (hr : 0 < r) {v : κ → K} (hv : Orthonormal ℂ v) :
    (compression (W E P D hr) v).det.re ≤ (compression (J P D hr) v).det.re := by
  have h : (compression (J P D hr) v - compression (W E P D hr) v).PosSemidef := by
    convert gram_pos (J_ge_W E P D hr) v using 1
    ext i j
    simp [compression, inner_sub_right]
  exact (Complex.le_def.mp (Finite.det_mono (compression_pos (W_ge_one E P D hr) hv) h)).1

theorem upper (hr : 0 < r) (hbd : BddAbove (sections (J P D hr))) :
    FormDet.det (J P D hr) ∈ upperBounds (sections (W E P D hr)) := by
  rintro _ ⟨ι,hι,hι',v,hv,rfl⟩
  exact (compression_le E P D hr hv).trans ((det_lub hbd).1 (section_mem _ hv))

theorem W_bounded (hr : 0 < r) (hbd : BddAbove (sections (J P D hr))) :
    BddAbove (sections (W E P D hr)) := ⟨_, upper E P D hr hbd⟩

theorem det_le (hr : 0 < r) (hbd : BddAbove (sections (J P D hr))) :
    FormDet.det (W E P D hr) ≤ FormDet.det (J P D hr) :=
  (det_lub (W_bounded E P D hr hbd)).2 (upper E P D hr hbd)

variable {I : Type*} {l : Filter I}

/-- Strong convergence lifts to W for any fixed right hand side. -/
theorem W_strong (U : I → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (U i)]
    (hU : ∀ y, Tendsto (fun i => ‖perpPart (U i) y‖) l (𝓝 0))
    (P : H →L[ℂ] H) (D : K →L[ℂ] H) (hr : 0 < r) (x : K) :
    Tendsto (fun i => W (U i) P D hr x) l (𝓝 (J P D hr x)) := by
  have h := Galerkin.strong U hU (adjoint P) hr (D x)
  exact tendsto_const_nhds.add (((adjoint D).continuous.tendsto _).comp h)

/-- Determinants converge on each fixed finite section. -/
theorem strong (U : I → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (U i)]
    (hU : ∀ y, Tendsto (fun i => ‖perpPart (U i) y‖) l (𝓝 0))
    (P : H →L[ℂ] H) (D : K →L[ℂ] H) (hr : 0 < r) (v : κ → K) :
    Tendsto (fun i => (compression (W (U i) P D hr) v).det.re) l
      (𝓝 (compression (J P D hr) v).det.re) := by
  have hm : Tendsto (fun i => compression (W (U i) P D hr) v) l
      (𝓝 (compression (J P D hr) v)) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    exact (tendsto_const_nhds (x := v a)).inner (W_strong U hU P D hr (v b))
  have hd : Continuous (fun A : Matrix κ κ ℂ => A.det) := continuous_id.matrix_det
  exact ((Complex.continuous_re.comp hd).tendsto _).comp hm

/-- Supremum of the finite sections converges to the full determinant.
The upper bound comes from the order interval. For the lower bound an
arbitrary strict sublevel of the supremum is reached by some finite
section, which can then be held fixed as the net varies. -/
theorem tendsto_det (U : I → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (U i)]
    (hU : ∀ y, Tendsto (fun i => ‖perpPart (U i) y‖) l (𝓝 0))
    (P : H →L[ℂ] H) (D : K →L[ℂ] H) (hr : 0 < r)
    (hbd : BddAbove (sections (J P D hr))) :
    Tendsto (fun i => FormDet.det (W (U i) P D hr)) l (𝓝 (FormDet.det (J P D hr))) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨s,⟨ι,hι,hι',v,hv,rfl⟩,hvs,_⟩ := (det_lub hbd).exists_between ht
    filter_upwards [(strong U hU P D hr v).eventually (eventually_gt_nhds hvs)] with i hi
    exact hi.trans_le ((det_lub (W_bounded (U i) P D hr hbd)).1 (section_mem _ hv))
  · intro t ht
    exact Eventually.of_forall fun i => (det_le (U i) P D hr hbd).trans_lt ht

end Hyponormal.CutOrder
