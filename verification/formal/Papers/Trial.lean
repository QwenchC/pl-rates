import Papers.CloudFar
import Family.FullLine
/-! Exact one-step data with strict room for a quadratic objective on the same line. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 

def probe (Y : E) (t : ℝ) (x : E) := x-t • Y

structure Trial (F : Smooth E) (o x : E) (p H Q : ℝ) (Y : E) (θ : ℝ) : Prop where
  hp : p ∈ Ioo (0:ℝ) 1
  hH : 0 < H
  hQ : Q ∈ Ioo (0:ℝ) 1
  hx : 0 < F.f x
  upper : ∀ z, F.f z ≤ ‖z-o‖^2/2
  start : 2*F.f x < ‖x-o‖^2
  endgap : 2*(Q*F.f x) < ‖probe Y H x-o‖^2
  eqn : F.f (probe Y H x) = Q*F.f x
  line : ∀ t : ℝ, Q*F.f x + p/2*‖(H-t) • Y‖^2 ≤ F.f (probe Y t x)
  nonzero : Y ≠ 0
  error : ‖Y-F.g x‖≤θ*‖F.g x‖

omit [CompleteSpace E] in
lemma cloud_strict (D : Cloud M o B) (h : ‖M.grad x‖^2 < 2*M.value x) :
    2*M.value x < ‖x-o‖^2 := by
  obtain ⟨u,hu,he,h0⟩ := D.center
  by_contra! hh
  have h1 : cost M.m x u ≤ M.value x := by rw [cost,he,h0];linarith
  have h2 : IsMinOn (cost M.m x) M.S u := isMinOn_iff.mpr fun v hv =>
    h1.trans (isMinOn_iff.mp (M.minimal x) v hv)
  obtain ⟨hg,hf⟩ := M.hit x hu (support_of_min M.cvx hu h2)
  rw [hg,hf,cost,he,h0] at h
  linarith

namespace Trial
variable (D : Trial F o x p H Q Y θ)
include D

lemma strict (ht : t ≠ H) : Q*F.f x < F.f (probe Y t x) := by
  have hn := norm_pos_iff.mpr (smul_ne_zero (sub_ne_zero.mpr ht.symm) D.nonzero)
  exact (lt_add_of_pos_right _ (mul_pos (half_pos D.hp.1) (sq_pos_of_pos hn))).trans_le (D.line t)

lemma line_room : ∃ δ ∈ Ioo (0:ℝ) 1,
    2*F.f x < (1-δ)*‖x-o‖^2 ∧ ∀ t : ℝ, 2*(Q*F.f x) < (1-δ)*‖probe Y t x-o‖^2 := by
  let g := Y
  let j := ⟪g,x-o⟫/‖g‖^2
  let w := probe Y j x-o
  have h0 : ⟪g,w⟫=0 := by
    unfold w
    rw [probe,sub_right_comm,inner_sub_right,real_inner_smul_right]
    change ⟪g,x-o⟫ - j*⟪g,g⟫=0
    unfold j
    rw [real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr D.nonzero)),
      sub_self]
  have hj : 2*(Q*F.f x) < ‖w‖^2 := by
    rcases eq_or_ne j H with he|he
    · unfold w;rw [he];exact D.endgap
    unfold w;linarith only [D.strict he,D.upper (probe Y j x)]
  have room (A Z : ℝ) (h : A < Z) : ∀ᶠ u : ℝ in 𝓝[>] 0, A < (1-u)*Z := by
    have hc : Continuous (fun u : ℝ => (1-u)*Z) := by fun_prop
    exact (continuousAt_const.eventually_lt (hc.continuousAt (x:=0)) (by simpa using h)).filter_mono
      nhdsWithin_le_nhds
  have hv : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨δ,hδ,h1,h2⟩ := (hv.and ((room _ _ D.start).and (room _ _ hj))).exists
  refine ⟨δ,hδ,h1,fun t => h2.trans_le <| mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hδ.2.le)⟩
  rw [show probe Y t x-o=(j-t) • g + w by unfold w g probe;module,
    norm_add_sq_real,real_inner_smul_left,h0]
  nlinarith

end Trial

end PL01.Family.Ties
