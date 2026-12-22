module

public import Hyponormal.Rectangular
public import Hyponormal.Frames

@[expose] public section


/-!
# Real traces of finite compressions along an ultrafilter

On operators with a convergent trace of finite compressions, the limit
defines a real linear form. We extend it algebraically to all operators
on the domain of D. Its values on D† X D are independent of the extension
and depend continuously on X by the finite Hilbert–Schmidt bound.
No continuity on all operators on the domain of D is asserted.
-/

noncomputable section
open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
namespace Hyponormal.Frames
open Rectangular
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => (H →L[ℂ] H)
local notation "Out" => (K →L[ℂ] K)

structure TraceData (D : K →L[ℂ] H) (f : Ultrafilter (Frame K)) where
  tr : Out →+ ℝ
  τ : Op →L[ℝ] ℝ
  eq : ∀ X, tr (Rectangular.pack D X) = τ X
  lim : ∀ {V : Frame K → Op} {X : Op},
    Tendsto V (f : Filter (Frame K)) (𝓝 X) →
    Tendsto (fun b => sumTr D b (V b)) (f : Filter (Frame K)) (𝓝 (τ X))

private def diagSum (b : Frame K) : Out →ₗ[ℝ] ℝ where
  toFun A := ∑ i, (⟪b.v i, A (b.v i)⟫_ℂ).re
  map_add' A B := by
    simp only [add_apply,inner_add_right,Complex.add_re,Finset.sum_add_distrib]
  map_smul' t A := by
    simp only [smul_apply,← Complex.coe_smul t,inner_smul_right,
      Complex.re_ofReal_mul, RingHom.id_apply,smul_eq_mul,Finset.mul_sum]

private def domain (f : Ultrafilter (Frame K)) : Submodule ℝ Out where
  carrier := {A : Out | ∃ r : ℝ, Tendsto (fun b => diagSum b A) (f : Filter (Frame K)) (𝓝 r)}
  zero_mem' := by
    refine ⟨0,?_⟩
    simp only [map_zero]
    exact tendsto_const_nhds
  add_mem' := by
    rintro A B ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x+y,?_⟩
    simp only [map_add]
    exact hx.add hy
  smul_mem' := by
    rintro t A ⟨x,hx⟩
    refine ⟨t*x,?_⟩
    simp only [map_smul,smul_eq_mul]
    exact hx.const_mul t

private def limitMap (f : Ultrafilter (Frame K)) : domain f →ₗ[ℝ] ℝ where
  toFun A := limUnder (f : Filter (Frame K)) (fun b => diagSum b A.val)
  map_add' A B := by
    apply Tendsto.limUnder_eq
    simp only [Submodule.coe_add,map_add]
    exact (tendsto_nhds_limUnder A.property).add (tendsto_nhds_limUnder B.property)
  map_smul' t A := by
    apply Tendsto.limUnder_eq
    simp only [Submodule.coe_smul,map_smul,RingHom.id_apply,smul_eq_mul]
    exact (tendsto_nhds_limUnder A.property).const_mul t

variable (D : K →L[ℂ] H)

private lemma diagSum_pack (b : Frame K) (X : Op) :
    diagSum b (pack D X) = sumTr D b X := by
  simp only [diagSum,LinearMap.coe_mk,AddHom.coe_mk,pack_apply,
    comp_apply,adjoint_inner_right,sumTr]

omit [CompleteSpace K] [CompleteSpace H] in
lemma sumTr_bound {L : ℝ} (hd : FormDet.HSBdd D L) (b : Frame K) (X : Op) :
    ‖sumTr D b X‖ ≤ L * ‖X‖ := by
  unfold sumTr
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hd b.v b.orth) (norm_nonneg X))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)

private lemma pack_mem (f : Ultrafilter (Frame K)) {L : ℝ}
    (hd : FormDet.HSBdd D L) (X : Op) : pack D X ∈ domain f := by
  let g (b : Frame K) := diagSum b (pack D X)
  have h : Metric.closedBall (0:ℝ) (L * ‖X‖) ∈ Ultrafilter.map g f := by
    rw [Ultrafilter.mem_map,← Ultrafilter.mem_coe]
    apply Eventually.of_forall
    intro b
    rw [Metric.mem_closedBall,dist_zero_right]
    unfold g
    rw [diagSum_pack]
    exact sumTr_bound D hd b X
  obtain ⟨r,_,hr⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ h
  rw [Ultrafilter.coe_map] at hr
  exact ⟨r,hr⟩

private lemma trace_extend (f : Ultrafilter (Frame K)) {L : ℝ}
    (hd : FormDet.HSBdd D L) :
    ∃ e : Out →ₗ[ℝ] ℝ, ∀ X : Op, Tendsto (fun b => sumTr D b X)
      (f : Filter (Frame K)) (𝓝 (e (pack D X))) := by
  obtain ⟨e,he⟩ := (limitMap f).exists_extend
  refine ⟨e,fun X => ?_⟩
  let a : domain f := ⟨pack D X,pack_mem D f hd X⟩
  have ha : e (pack D X) = limitMap f a := DFunLike.congr_fun he a
  rw [ha]
  simp_rw [← diagSum_pack]
  exact tendsto_nhds_limUnder a.property

theorem trace_exists (f : Ultrafilter (Frame K)) {L : ℝ}
    (hd : FormDet.HSBdd D L) : Nonempty (TraceData D f) := by
  obtain ⟨e,he⟩ := trace_extend D f hd
  let l := e.comp ((pack D).restrictScalars ℝ).toLinearMap
  have hl (X : Op) : ‖l X‖ ≤ L * ‖X‖ :=
    le_of_tendsto (he X).norm (Eventually.of_forall fun b => sumTr_bound D hd b X)
  refine ⟨e.toAddMonoidHom,l.mkContinuous L hl,fun _ => rfl,?_⟩
  intro V X h
  have h₀ := (tendsto_iff_norm_sub_tendsto_zero.mp h).const_mul L
  rw [mul_zero] at h₀
  have hdif : Tendsto (fun b => sumTr D b (V b - X)) (f : Filter (Frame K)) (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun b => sumTr_bound D hd b (V b - X)) h₀
  have ha := hdif.add (he X)
  simp only [← diagSum_pack,map_sub,sub_add_cancel,zero_add] at ha
  simpa only [diagSum_pack] using! ha

end Hyponormal.Frames
