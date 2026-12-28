import Family.Splice
/-! Straight segments cover all small steps through one and also close the trace. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

namespace Knot
variable (a : Knot E)

def duration (κ : Param) (r : ℝ) := (1-r)*a.w/κ.a
def endLine (κ : Param) (r : ℝ) : Knot E :=
  ⟨a.z+a.duration κ r • a.t,r*a.w,a.t⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma end_eq (κ : Param) (r : ℝ) :
    a.w-κ.a*a.duration κ r=r*a.w := by
  unfold duration
  rw [mul_div_cancel₀ _ κ.ha.ne'];ring

lemma line_score (κ : Param) (ht : ‖a.t‖=1) (s : ℝ) :
    score κ (a.slope κ) (a.z+s • a.t,a.w-κ.a*s) - score κ (a.slope κ) a.data =
      κ.A*s^2/2 := by
  rw [slope,data,score_diff κ.ha,grad,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    inner_neg_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,ht,Param.A]
  ring

variable {a : Knot E}

lemma straight (H : Sector κ U) (ht : a.t ∈ U) (hw : 0 < a.w) (hr : r ≤ 1) :
    ∃ K, Segment κ U a (a.endLine κ r) K := by
  have ht' := H.unit _ ht
  let P : Piece κ U := {
    pos := κ.ha
    w := a.w
    time := a.duration κ r
    dur := div_nonneg (mul_nonneg (sub_nonneg.mpr hr) hw.le) κ.ha.le
    path s := a.z+s • a.t
    T _ := a.t
    norm _ _ := ht'
    inSector _ _ := ht
    cone _ _ v hv := H.pair _ hv _ ht
    der s _ := by
      have h := ((hasDerivAt_id' s).smul_const a.t).const_add a.z
      rw [one_smul] at h
      exact h.hasDerivWithinAt }
  let B := a.endLine κ r
  have he : P.sample 0=a.data := by
    change (a.z+(0:ℝ) • a.t,a.w-κ.a*0)=_
    rw [zero_smul,add_zero,mul_zero,sub_zero];rfl
  have hf : P.sample P.time=B.data := by
    change (a.z+a.duration κ r • a.t,a.w-κ.a*a.duration κ r)=_
    rw [end_eq];rfl
  refine ⟨P.graph,ht,ht,P.compact,⟨he ▸ P.left,?_⟩,⟨hf ▸ P.right,?_⟩,?_,?_,?_,?_⟩
  · apply isMinOn_iff.mpr
    rintro _ ⟨t,_,rfl⟩
    exact sub_nonneg.mp ((a.line_score κ ht' t).symm ▸
      (div_nonneg (mul_nonneg κ.Apos.le (sq_nonneg t)) (by norm_num)))
  · apply isMinOn_iff.mpr
    rintro _ ⟨t,_,rfl⟩
    have hs : P.sample t=(B.z+(t-a.duration κ r) • B.t,B.w-κ.a*(t-a.duration κ r)) := by
      change (a.z+t • a.t,a.w-κ.a*t)=(a.z+a.duration κ r • a.t+(t-a.duration κ r) • a.t,
        r*a.w-κ.a*(t-a.duration κ r))
      congr 1
      · module
      · linarith only [a.end_eq κ r]
    rw [hs,← sub_nonneg,B.line_score κ ht']
    exact div_nonneg (mul_nonneg κ.Apos.le (sq_nonneg _)) (by norm_num)
  · intro v hv
    have h := P.between hv
    rw [he,hf] at h
    exact h
  · exact fun _ h _ h' => P.align h h'
  · intro v hv h q hm
    exact P.tangent hv (by rw [hf];exact h) hm
  intro v hv
  have h : B.slope κ-a.slope κ=(κ.A*a.duration κ r) • a.t := by
    change -((r*a.w) • a.t)+κ.m • (a.z+a.duration κ r • a.t)-(-(a.w • a.t)+κ.m • a.z)=_
    rw [← a.end_eq κ r,Param.A]
    module
  rw [h,real_inner_smul_left]
  exact mul_nonneg (mul_nonneg κ.Apos.le P.dur) (H.pos _ ht v hv)

lemma line_step (a : Knot E) (κ : Param) (h : ℝ) :
    a.pt-h • a.grad = (a.endLine κ (1-κ.p*h)).pt := by
  change a.z+ -(a.w • a.t)-h • -(a.w • a.t)=
    a.z+a.duration κ (1-κ.p*h) • a.t+ -(((1-κ.p*h)*a.w) • a.t)
  have he : a.duration κ (1-κ.p*h) = (h-κ.p*h)*a.w := by
    have ha := κ.ha
    unfold duration Param.p
    field_simp
    ring
  rw [he]
  module

end Knot
#print axioms Knot.straight
end PL01.Family.Schedule
