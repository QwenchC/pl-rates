import Papers.Trial
import Papers.MixContact
import Papers.TailBasin
/-! Assemble the one-arc data needed by the gluing argument. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 

structure Template (M : Lift E) (o x : E) (B p H Q : ℝ) (Y : E) (θ : ℝ) : Prop where
  cloud : Cloud M o B
  data : Trial (Interp.smooth M) o x p H Q Y θ
  pl : PL (Interp.smooth M) p
  positive : ∀ y, y ≠ o → 0 < M.value y
  near : ∀ᶠ y in 𝓝 o, ‖M.grad y - (y-o)‖ ≤ (1-p)*‖y-o‖
  contact : ∀ y, 0 < M.value y → ‖M.grad y‖^2 ≤ 2*p*M.value y →
    ‖M.grad y-(y-o)‖^2 < (1-p)*‖y-o‖^2

variable [FiniteDimensional ℝ E]

lemma compact_cloud (D : Tail E κ r) (hm : 0 < κ.m) :
    ∃ B, Cloud D.trace.lift D.endPt B := by
  obtain ⟨u,hu,hub⟩ := (compact_hull D.trace.Kcompact).exists_isMaxOn
    (f:=fun v => ‖v.1-D.endPt‖) (D.trace.Sne.mono (fun _ h => in_hull h)) (by fun_prop)
  refine ⟨‖u.1-D.endPt‖+1,hm,by positivity,?_,fun v hv =>
    (isMaxOn_iff.mp hub v hv).trans (by linarith),?_⟩
  · intro v hv
    refine le_trans (by simp : (0:ℝ) ≤ 0/2*‖v.1-D.endPt‖^2-0)
      (growth hm.le le_rfl (S:=D.trace.S) ?_ hv)
    rintro _ ⟨k,_,rfl⟩
    rw [Trace.energy_tag]
    have := κ.ha
    simp only [zero_div,zero_mul,sub_zero]
    positivity
  refine ⟨tag κ (D.endPt,0),in_hull (mem_image_of_mem _ D.end_mem),rfl,?_⟩
  change energy κ.m (tag κ (D.endPt,0))=0
  rw [Trace.energy_tag];simp

lemma near (D : Tail E κ r) : ∀ᶠ y in 𝓝 D.endPt,
    ‖D.trace.lift.grad y-(y-D.endPt)‖ ≤ (1-κ.p)*‖y-D.endPt‖ := by
  filter_upwards [D.local_quadratic] with y h
  change ‖D.trace.objective.g y-(y-D.endPt)‖ ≤ _
  have ha := κ.ha
  have hn : 0 ≤ D.shift y := le_max_left _ _
  rw [h.1,Tail.back,sub_sub_sub_cancel_left,sub_sub_cancel,norm_smul,Real.norm_eq_abs,D.unit,
    abs_of_nonneg hn,mul_one,show 1-κ.p=1/(1+κ.a) by unfold Param.p;field_simp;ring,
    one_div,← div_eq_inv_mul]
  have hi := (abs_le.mp (abs_real_inner_le_norm (y-D.endPt) D.T)).1
  rw [D.unit,mul_one] at hi
  exact max_le (by positivity) (div_le_div_of_nonneg_right (by linarith only [hi]) (by positivity))

lemma strict_vertex (C : Pattern κ d r) (A : Axes E) {i : ℕ} (hi : i ≤ 1)
    (D : Cloud (C.cutTail A 1).trace.lift (C.cutTail A 1).endPt B) :
    2*(C.finite A 1).f (C.iteratePt A i) < ‖C.iteratePt A i-(C.cutTail A 1).endPt‖^2 := by
  apply cloud_strict D
  change ‖(C.finite A 1).g (C.iteratePt A i)‖^2 < 2*(C.finite A 1).f (C.iteratePt A i)
  rw [(C.finite_hit A hi).1,(C.finite_hit A hi).2,Pattern.gradAt,C.gnorm _ (pow_pos C.rpos _),
    mul_pow,← pow_mul,mul_comm i,pow_mul]
  have ha := C.pos
  have hr := C.rpos
  linarith only [show 0 < (r^2)^i*(1/(2*κ.a)) by positivity]

end PL01.Family.Ties
