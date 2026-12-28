import Family.Piece
import Family.Turn
/-! The curved and straight pieces of a self-repeating descent step. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def supportSlope (κ : Param) (x g : E) := g+κ.m • x

lemma score_diff {κ : Param} (ha : 0 < κ.a) (x g Z : E) (w t : ℝ) :
    score κ (supportSlope κ x g) (x+Z,w-κ.a*t) - score κ (supportSlope κ x g) (x,w) =
      -w*t+κ.a*t^2/2 + κ.m/2*‖Z‖^2 - ⟪g,Z⟫ := by
  simp only [score,height,supportSlope,norm_add_sq_real,inner_add_right,inner_add_left,
    real_inner_smul_left]
  field_simp
  ring

namespace Pattern
variable {κ : Param} {d r w : ℝ} (C : Pattern κ d r) (D : Axes E) (x : E)
def lastT := D.T (angle κ C.z C.v)
def lastN := D.N (angle κ C.z C.v)
def joinPoint (w : ℝ) := x+C.Z D w (C.time w)
def lastPoint (w : ℝ) := C.joinPoint D x w+(C.Δ*w) • C.lastT D
def q0 (w : ℝ) := supportSlope κ x (C.g D w)
def q1 (w : ℝ) := supportSlope κ (C.lastPoint D x w) (C.g (C.nextAxes D) (r*w))

lemma extra_pos (hw : 0 < w) : 0 ≤ C.Δ*w := mul_nonneg C.extra hw.le
lemma straight_end (w : ℝ) : C.ρ*w-κ.a*(C.Δ*w) = r*w := by rw [C.end₂];ring
lemma last_t (hw : 0 < w) : C.T D w (C.time w) = C.lastT D := by rw [T,C.ang_end hw];rfl
lemma last_n (hw : 0 < w) : C.N D w (C.time w) = C.lastN D := by rw [N,C.ang_end hw];rfl
lemma last_orth : ⟪C.lastN D,C.lastT D⟫=0 := by rw [lastN,lastT,D.NT,sub_self,sin_zero]
lemma last_unit : ⟪C.lastT D,C.lastT D⟫=1 := by
  rw [real_inner_self_eq_norm_sq,lastT,D.Tnorm,one_pow]

def arc (hw : 0 < w) : Piece κ (C.sector D) where
  pos := C.pos
  w := w
  time := C.time w
  dur := (C.time_pos hw).le
  path t := x+C.Z D w t
  T := C.T D w
  norm _ _ := D.Tnorm _
  inSector _ ht := C.in_sector D hw ht
  cone _ ht _ hu := C.sector_chord D hu (C.in_sector D hw ht)
  der _ ht := (C.ZderOn D hw ht).const_add x

def line (hw : 0 < w) : Piece κ (C.sector D) where
  pos := C.pos
  w := C.ρ*w
  time := C.Δ*w
  dur := C.extra_pos hw
  path t := C.joinPoint D x w+t • C.lastT D
  T _ := C.lastT D
  norm _ _ := D.Tnorm _
  inSector _ _ := C.in_sector_end D
  cone _ _ _ hu := C.sector_chord D hu (C.in_sector_end D)
  der t _ := by
    have h := ((hasDerivAt_id' t).smul_const (C.lastT D)).const_add (C.joinPoint D x w)
    rw [one_smul] at h
    exact h.hasDerivWithinAt

lemma arc_sample (hw : 0 < w) (t : ℝ) :
    (C.arc D x hw).sample t = (x+C.Z D w t,w-κ.a*t) := rfl
lemma line_sample (hw : 0 < w) (t : ℝ) :
    (C.line D x hw).sample t = (C.joinPoint D x w+t • C.lastT D,C.ρ*w-κ.a*t) := rfl

def block (hw : 0 < w) : JoinPieces κ (C.sector D) where
  first := C.arc D x hw
  second := C.line D x hw
  join := by
    change (C.arc D x hw).sample (C.time w) = (C.line D x hw).sample 0
    rw [C.arc_sample,C.line_sample,C.final_w,zero_smul,add_zero,mul_zero,sub_zero]
    rfl

lemma block_start (hw : 0 < w) : (C.block D x hw).start = (x,w) := by
  change (C.arc D x hw).sample 0 = _
  rw [C.arc_sample,C.Z_start D hw,add_zero,mul_zero,sub_zero]

lemma block_finish (hw : 0 < w) :
    (C.block D x hw).finish = (C.lastPoint D x w,r*w) := by
  change (C.line D x hw).sample (C.Δ*w) = _
  rw [C.line_sample,C.straight_end]
  rfl

lemma next_step (hw : 0 < w) :
    x+C.g D w-(1+d) • C.g D w = C.lastPoint D x w+C.g (C.nextAxes D) (r*w) := by
  have he := C.Z_end D hw
  rw [C.last_t D hw,C.last_n D hw] at he
  have ht : (C.P*w) • C.lastT D + (C.Δ*w) • C.lastT D = (r*w) • C.lastT D := by
    rw [← add_smul,← add_mul,← C.end₁]
  rw [lastPoint,joinPoint,C.next_g]
  change _ = x+C.Z D w (C.time w)+(C.Δ*w) • C.lastT D+
    ((-(r*w)) • C.lastT D - (C.z*(r*w)) • C.lastN D)
  rw [eq_sub_iff_add_eq.mpr he,neg_smul,← ht]
  module

lemma left_form (hw : 0 < w) : C.q0 D x w =
    (-(C.ρ*w)) • C.lastT D + C.B w (C.time w) • C.lastN D +
      κ.m • C.joinPoint D x w := by
  have h := C.normal D hw (right_mem_Icc.mpr (C.time_pos hw).le)
  rw [C.final_w,C.last_t D hw,C.last_n D hw] at h
  rw [q0,supportSlope,joinPoint,← h]
  module

lemma right_form (w : ℝ) : C.q1 D x w =
    (-(r*w)) • C.lastT D - (C.z*(r*w)) • C.lastN D +
      κ.m • C.lastPoint D x w := by rw [q1,supportSlope,C.next_g];rfl

lemma change_slope (hw : 0 < w) : C.q1 D x w-C.q0 D x w =
    (κ.A*(C.Δ*w)) • C.lastT D - (C.B w (C.time w)+C.z*(r*w)) • C.lastN D := by
  rw [C.right_form,C.left_form D x hw,lastPoint,C.end₂,Param.A]
  module

lemma forward (hw : 0 < w) : Forward (C.sector D) (C.q1 D x w-C.q0 D x w) := by
  intro u hu
  rw [C.change_slope D x hw,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  have hb := C.Bpos hw (t:=C.time w) ⟨C.time_pos hw,le_rfl⟩
  have hz := C.base
  have hr := C.rpos
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (C.sector_normal D hu)).trans (mul_nonneg
      (mul_nonneg (κ.Apos).le (C.extra_pos hw))
      (C.sector_forward D (C.in_sector_end D) _ hu)))

lemma arc_score (hw : 0 < w) {u : E × ℝ} (hu : u ∈ (C.arc D x hw).graph) :
    score κ (C.q0 D x w) u = score κ (C.q0 D x w) (x,w) := by
  obtain ⟨t,ht,rfl⟩ := hu
  rw [C.arc_sample,← sub_eq_zero,q0,score_diff (κ:=κ) C.pos]
  linarith only [C.edge D hw ht]

lemma line_score (hw : 0 < w) (q : E) (t : ℝ) :
    score κ q ((C.line D x hw).sample t) - score κ q ((C.line D x hw).sample 0) =
    κ.A/2*t^2 - ⟪q-C.q0 D x w,C.lastT D⟫*t := by
  have h := score_diff (κ:=κ) C.pos (C.joinPoint D x w) (q-κ.m • C.joinPoint D x w)
    (t • C.lastT D) (C.ρ*w) t
  rw [supportSlope,sub_add_cancel,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    show ‖C.lastT D‖ = 1 from D.Tnorm _,real_inner_smul_right] at h
  rw [C.line_sample,C.line_sample,zero_smul,add_zero,mul_zero,sub_zero,h,C.left_form D x hw]
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left,C.last_orth,C.last_unit,Param.A]
  ring

lemma score_start (hw : 0 < w) {u : E × ℝ} (hu : u ∈ (C.block D x hw).graph) :
    score κ (C.q0 D x w) (x,w) ≤ score κ (C.q0 D x w) u := by
  rcases hu with h|h
  · exact (C.arc_score D x hw h).ge
  obtain ⟨t,_,rfl⟩ := h
  have h0 : (C.line D x hw).sample 0 ∈ (C.arc D x hw).graph :=
    ((C.block D x hw).join ▸ (C.arc D x hw).right)
  have h1 := C.line_score D x hw (C.q0 D x w) t
  rw [sub_self,inner_zero_left,C.arc_score D x hw h0] at h1
  change _ ≤ score κ _ ((C.line D x hw).sample t)
  linarith only [h1,mul_nonneg (κ.Apos).le (sq_nonneg t)]

lemma last_score (hw : 0 < w) (t : ℝ) :
    score κ (C.q1 D x w) (C.lastPoint D x w,r*w) ≤
    score κ (C.q1 D x w) ((C.line D x hw).sample t) := by
  have h1 := C.line_score D x hw (C.q1 D x w) t
  have h2 := C.line_score D x hw (C.q1 D x w) (C.Δ*w)
  have he : (C.line D x hw).sample (C.Δ*w) = (C.lastPoint D x w,r*w) :=
    C.block_finish D x hw
  have hh : ⟪C.q1 D x w-C.q0 D x w,C.lastT D⟫ = κ.A*(C.Δ*w) := by
    rw [C.change_slope D x hw,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      C.last_orth,C.last_unit]
    ring
  rw [hh] at h1
  rw [he,hh] at h2
  linarith only [h1,h2,mul_nonneg (κ.Apos).le (sq_nonneg (t-C.Δ*w))]

lemma score_finish (hw : 0 < w) {u : E × ℝ} (hu : u ∈ (C.block D x hw).graph) :
    score κ (C.q1 D x w) (C.lastPoint D x w,r*w) ≤ score κ (C.q1 D x w) u := by
  rcases hu with h|h
  · have h1 := (C.arc D x hw).align h (C.arc D x hw).right ((C.arc D x hw).between h).1
    have h2 := score_swap (κ:=κ) (h1.2 _ (C.forward D x hw))
    have h3 := C.last_score D x hw 0
    have hj : (C.arc D x hw).sample (C.arc D x hw).time = (C.line D x hw).sample 0 :=
      (C.block D x hw).join
    rw [← hj] at h3
    rw [C.arc_score D x hw (C.arc D x hw).right,C.arc_score D x hw h] at h2
    linarith only [h3,h2]
  · obtain ⟨t,_,rfl⟩ := h
    exact C.last_score D x hw t

#print axioms score_finish
end Pattern
end PL01.Family
