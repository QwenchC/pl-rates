import Family.Straight
/-! A supported curved piece between two prescribed unit tangents. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

def enlarge (H : Sector κ U) (h : V ⊆ U) (P : Piece κ V) : Piece κ U where
  pos := κ.ha
  w := P.w
  time := P.time
  dur := P.dur
  path := P.path
  T := P.T
  norm := P.norm
  inSector t ht := h (P.inSector t ht)
  cone t ht v hv := H.pair v hv _ (h (P.inSector t ht))
  der := P.der

def enlargeBoth (H : Sector κ U) (h : V ⊆ U) (J : JoinPieces κ V) : JoinPieces κ U where
  first := enlarge H h J.first
  second := enlarge H h J.second
  join := J.join

variable {a : Knot E}

def Transition (κ : Param) (U : Set E) (a : Knot E) (h : ℝ) (y : E) :=
  ∃ (b : Knot E) (K : Set (E × ℝ)), b.t=y ∧ 0 < b.w ∧ Segment κ U a b K ∧
    a.pt-h • a.grad=b.pt ∧ b.value κ=gain κ h*a.value κ

lemma bend (P : Patch (level κ) V b) (C : Pattern κ d r) (hz : C.z=0)
    (hgain : gain κ (1+d)=r^2)
    (hx : a.t ∈ V) (hy : y ∈ V) (hw : 0 < a.w)
    (hdot : ⟪a.t,y⟫=cos (angle κ C.z C.v))
    (hf : Forward V (a.t-cos (angle κ C.z C.v) • y)) :
    Transition κ (fan V) a (1+d) y := by
  have hs := Real.sin_pos_of_pos_of_lt_pi C.angle_pos (by linarith only [C.angle',Real.pi_pos])
  obtain ⟨D,hx',hy'⟩ := axes_of (P.unit _ hx) (P.unit _ hy) hdot hs
  have hv := sector_inside C hz D (V:=V) (hx'.symm ▸ hx) (hy'.symm ▸ hy)
  let J := enlargeBoth P.sector hv (C.block D a.z hw)
  let B : Knot E := ⟨C.lastPoint D a.z a.w,r*a.w,y⟩
  have h0 : J.start=a.data := C.block_start D a.z hw
  have h1 : J.finish=B.data := C.block_finish D a.z hw
  have ht : C.lastT D=y := hy'
  have hg : C.g D a.w=a.grad := by
    rw [Pattern.g,hz,Mzero,one_mul,Knot.grad,← hx',Axes.T,cos_zero,sin_zero]
    module
  have hg' : C.g (C.nextAxes D) (r*a.w)=B.grad := by
    rw [C.next_g,show C.z*(r*a.w)=0 by rw [hz,zero_mul],zero_smul,sub_zero,neg_smul]
    change -((r*a.w) • C.lastT D) = -((r*a.w) • y)
    rw [ht]
  have ha : C.q0 D a.z a.w=a.slope κ := by rw [Pattern.q0,hg];rfl
  have hb : C.q1 D a.z a.w=B.slope κ := by rw [Pattern.q1,hg'];rfl
  refine ⟨B,J.graph,rfl,mul_pos C.rpos hw,?_,?_,?_⟩
  · refine ⟨P.mem_fan hx,P.mem_fan hy,J.compact,⟨h0 ▸ J.left,?_⟩,⟨h1 ▸ J.right,?_⟩,
      ?_,fun _ h _ h' => J.align h h',?_,?_⟩
    · apply isMinOn_iff.mpr
      intro u hu
      rw [← ha]
      exact C.score_start D a.z hw hu
    · apply isMinOn_iff.mpr
      intro u hu
      rw [← hb]
      exact C.score_finish D a.z hw hu
    · intro u hu
      have h := J.interval hu
      rw [h0,h1] at h
      exact h
    · intro u hu h q hm
      exact J.tangent hu (by rw [h1];exact h) hm
    intro u hu
    rw [← ha,← hb,C.change_slope D a.z hw,inner_sub_left,real_inner_smul_left,
      real_inner_smul_left,ht,hz,zero_mul,add_zero]
    have hi : ⟪C.lastN D,u⟫ ≤ 0 := by
      apply normal_sign D hs _ hu
      rw [hx',hy']
      exact on_fan hf
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (C.Bpos hw ⟨C.time_pos hw,le_rfl⟩).le hi).trans (mul_nonneg
      (mul_nonneg κ.Apos.le (C.extra_pos hw)) (P.sector.pos _ (P.mem_fan hy) _ hu)))
  · have h := C.next_step D a.z hw
    rw [hg,hg'] at h
    exact h
  · rw [Knot.value_eq B κ (P.unit _ hy),Knot.value_eq a κ (P.unit _ hx),hgain]
    change (r*a.w)^2*_ = _
    ring
#print axioms bend
end PL01.Family.Schedule
