import Papers.ReadingScale
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

namespace Lists
variable {l : List ℝ}

open Schedule
variable {a z : Knot E} {V : Set E} {b : E}

omit [CompleteSpace E] in
theorem arc_only (B : Patch (level κ) V b) (C : Pattern κ d r) (hz : C.z=0)
    (hx : a.t ∈ V) (hy : y ∈ V) (hw : 0 < a.w)
    (hdot : ⟪a.t,y⟫=cos (angle κ C.z C.v))
    (hf : Forward V (a.t-cos (angle κ C.z C.v) • y)) :
    ∃ (j : Knot E) (K : Set (E × ℝ)), j.t=y ∧ j.w=C.ρ*a.w ∧ Segment κ (fan V) a j K ∧
      a.pt-(1+d) • a.grad=j.z-(C.P*a.w) • y := by
  have hs := Real.sin_pos_of_pos_of_lt_pi C.angle_pos (by linarith only [C.angle',Real.pi_pos])
  obtain ⟨D,hx',hy'⟩ := axes_of (B.unit _ hx) (B.unit _ hy) hdot hs
  have hv := sector_inside C hz D (V:=V) (hx'.symm ▸ hx) (hy'.symm ▸ hy)
  let J := enlarge B.sector hv (C.arc D a.z hw)
  let K : Knot E := ⟨C.joinPoint D a.z a.w,C.ρ*a.w,y⟩
  have h0 : J.sample 0=a.data := C.block_start D a.z hw
  have h1 : J.sample J.time=K.data := by
    change (C.arc D a.z hw).sample (C.time a.w)=_
    rw [C.arc_sample,C.final_w]
    rfl
  have ht : C.lastT D=y := hy'
  have hg : C.g D a.w=a.grad := by
    rw [Pattern.g,hz,Mzero,one_mul,Knot.grad,← hx',Axes.T,cos_zero,sin_zero]
    module
  have ha : C.q0 D a.z a.w=a.slope κ := by rw [Pattern.q0,hg];rfl
  have hb : Forward (fan V) (K.slope κ-a.slope κ) := by
    have hh : K.slope κ-a.slope κ= -(C.B a.w (C.time a.w) • C.lastN D) := by
      rw [← ha,C.left_form D a.z hw,ht]
      change -((C.ρ*a.w) • y)+κ.m • C.joinPoint D a.z a.w-_ = _
      module
    intro u hu
    have hi : ⟪C.lastN D,u⟫ ≤ 0 := by
      apply normal_sign D hs _ hu
      rw [hx',hy']
      exact on_fan hf
    rw [hh,inner_neg_left,real_inner_smul_left]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
      (C.Bpos hw ⟨C.time_pos hw,le_rfl⟩).le hi)
  refine ⟨K,J.graph,rfl,rfl,?_,?_⟩
  · refine ⟨B.mem_fan hx,B.mem_fan hy,J.compact,⟨h0 ▸ J.left,?_⟩,⟨h1 ▸ J.right,?_⟩,
      ?_,fun _ h _ h' => J.align h h',?_,hb⟩
    · apply isMinOn_iff.mpr
      intro u hu
      rw [← ha]
      exact (C.arc_score D a.z hw hu).ge
    · apply isMinOn_iff.mpr
      intro u hu
      have hh := (J.align hu J.right (J.between hu).1).2 _ hb
      have hv' := score_swap (κ:=κ) hh
      rw [← ha,C.arc_score D a.z hw J.right,C.arc_score D a.z hw hu,h1] at hv'
      linarith only [hv']
    · intro u hu
      have h := J.between hu
      rw [h0,h1] at h
      exact h
    intro u hu h q hm
    exact J.tangent hu (by rw [h1];exact h) hm
  have h := C.next_step D a.z hw
  rw [hg,Pattern.lastPoint,C.next_g,ht,hz,zero_mul,zero_smul,sub_zero,neg_smul] at h
  rw [Knot.pt,h]
  change _=C.joinPoint D a.z a.w-_
  rw [hz] at hy'
  rw [hy',show r*a.w=(C.P+C.Δ)*a.w from congrArg (· *a.w) C.end₁]
  module

end Lists

end Relative.Saturated
end PL01.Family
