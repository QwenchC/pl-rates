import Family.RStrict
/-! Size bounds for testing perturbed queries and rounded coefficients. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle


open Scheme
variable {a t : ℝ}

namespace Scheme.Short
variable (z : Short a t)
include z

lemma d_tight : d a t ∈ Icc 0.5 1 := by
  refine ⟨?_,z.prices.d.2⟩
  rw [d,le_div_iff₀ z.μp]
  have hh : 0.82 ≤ 2*θ a t+t := by linarith only [z.pos,z.θ_box.1]
  linarith only [mul_le_mul z.u_box.1 hh (by norm_num) (by linarith only [z.u_box.1]),z.μ_box.2]

lemma uv : u a t*v a t ∈ Icc 0.7 0.72 := by
  have hu : 0 ≤ u a t := by linarith only [z.u_box.1]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left z.v_box.1 hu,z.u_box.1]
  · linarith only [mul_le_mul_of_nonneg_left z.v_box.2 hu,z.u_box.2,z.hi]

lemma h_box : h a t ∈ Icc 1 1.5 := by
  have hu : 0 ≤ u a t := by linarith only [z.u_box.1]
  have hz := sub_pos.mpr z.ta
  have ht : u a t*(1-d a t)-a*d a t ∈ Icc (-1) 1 := by
    have hl := mul_nonneg hu (sub_nonneg.mpr z.d_tight.2)
    have he := mul_nonneg z.ap.le z.d_box.1
    exact ⟨by linarith only [hl,mul_le_mul_of_nonneg_left z.d_tight.2 z.ap.le,z.hi],
      by linarith only [he,mul_nonneg hu z.d_box.1,z.hi,z.u_box.2]⟩
  unfold h
  constructor
  · rw [le_div_iff₀ hz]
    linarith only [z.uv.1,mul_le_mul_of_nonneg_left ht.1 z.pos.le,
      z.tiny,mul_pos z.ap z.pos]
  · rw [div_le_iff₀ hz]
    linarith only [z.uv.2,mul_le_mul_of_nonneg_left ht.2 z.pos.le,z.tiny,
      mul_le_mul_of_nonneg_left z.hi z.pos.le]

lemma r_box : r a t ∈ Icc 0.5 1.1 := by
  have hh : h a t-d a t ∈ Icc 0 2 := by
    exact ⟨by linarith only [z.h_box.1,z.d_box.2,z.hi,z.tiny],
           by linarith only [z.h_box.2,z.d_box.1]⟩
  unfold r
  have he := mul_pos z.pos z.ap
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh.2 he.le,
     mul_le_mul_of_nonneg_left z.hi z.pos.le,z.tiny,
     mul_le_mul_of_nonneg_right z.u_box.1 z.ap.le,z.lo]
  · linarith only [mul_nonneg he.le hh.1,mul_le_mul_of_nonneg_right z.u_box.2 z.ap.le,z.root]
end Scheme.Short

structure Row where
  α : ℝ
  c : ℝ
  b : ℝ

def Params.row (q : Params) (j : Bool) : Row :=
  ⟨1+(if j then q.d else q.h),1+q.h+q.r,q.b⟩

structure Valid (v : Row) : Prop where
  α : v.α ∈ Icc 1.5 2.5
  c : v.c ∈ Icc 2.5 3.6
  b : v.b ∈ Icc 2 2.5

lemma valid (z : Short a t) (j : Bool) : Valid ((scheme a t).row j) := by
  cases j <;> constructor <;> simp only [Params.row,scheme,ite_true,ite_false,Bool.false_eq_true]
  all_goals constructor <;> linarith only [z.d_tight.1,z.d_tight.2,z.h_box.1,
    z.h_box.2,z.r_box.1,z.r_box.2,z.b_box.1,z.b_box.2]

variable {D : ℝ} {F : Smooth E}

lemma Model.coco (m : Model D F) (hd : 0 < D) (x y : E) :
    ‖negGrad F y-negGrad F x‖^2 ≤ ⟪negGrad F x-negGrad F y,y-x⟫ := by
  have h := add_nonneg (m.fees hd x y) (m.fees hd y x)
  rw [←real_inner_self_eq_norm_sq]
  simp only [fee,inner_sub_left,inner_sub_right,inner_add_right] at h ⊢
  linarith only [h]

lemma Model.grow (m : Model D F) (hd : 0 < D) (x : E) {c : ℝ} (h : c ∈ Icc 1.5 2.5) :
    ‖negGrad F (x+c • negGrad F x)‖ ≤ 1.5*‖negGrad F x‖ := by
  let A := negGrad F x
  let B := negGrad F (x+c • A)
  have hz : |(c-2)/2| ≤ 1/4 := by rw [abs_le];constructor <;> linarith only [h.1,h.2]
  have hc : ‖B+((c-2)/2) • A‖ ≤ c/2*‖A‖ := by
    have hw : ‖B-A‖^2 ≤ ⟪A-B,x+c • A-x⟫ := m.coco hd _ _
    rw [add_sub_cancel_left,real_inner_smul_right,inner_sub_left,
       real_inner_self_eq_norm_sq,norm_sub_sq_real] at hw
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith only [h.1]) (norm_nonneg _))).mp
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith only [hw]
  have hy := norm_sub_le (B+((c-2)/2) • A) (((c-2)/2) • A)
  rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at hy
  change ‖B‖ ≤ 1.5*‖A‖
  linarith only [hc,hy,mul_le_mul_of_nonneg_right hz (norm_nonneg A),
     mul_le_mul_of_nonneg_right h.2 (norm_nonneg A)]


def Row.point (v : Row) (F : Smooth E) := v.α • negGrad F 0
def Row.out (v : Row) (F : Smooth E) :=
  v.c • negGrad F 0+v.b • negGrad F (v.point F)

lemma ng_lip (F : Smooth E) (x y : E) :
    ‖negGrad F x-negGrad F y‖ ≤ ‖x-y‖ := by
  rw [negGrad,negGrad,neg_sub_neg,norm_sub_rev]
  exact F.lip x y

variable {v : Row}
lemma Valid.boundB (h : Valid v) (m : Model D F) (hd : 0 < D) :
    ‖negGrad F (v.point F)‖ ≤ 1.5*‖negGrad F 0‖ := by
  simpa only [Row.point,zero_add] using m.grow hd 0 h.α

lemma Valid.boundC (h : Valid v) (m : Model D F) (hd : 0 < D) :
    ‖negGrad F (v.out F)‖ ≤ 4.5*‖negGrad F 0‖ := by
  have hg := m.grow hd (v.point F) (c:=v.b)
    ⟨by linarith only [h.b.1],h.b.2⟩
  have hi := norm_sub_le_norm_sub_add_norm_sub (negGrad F (v.out F))
    (negGrad F (v.point F+v.b • negGrad F (v.point F))) 0
  rw [sub_zero,sub_zero] at hi
  have hh := ng_lip F (v.out F) (v.point F+v.b • negGrad F (v.point F))
  have he : ‖v.out F-(v.point F+v.b • negGrad F (v.point F))‖ ≤ 2.1*‖negGrad F 0‖ := by
    rw [Row.out,add_sub_add_right_eq_sub,Row.point,←sub_smul,norm_smul,Real.norm_eq_abs,
       abs_of_nonneg (by linarith only [h.c.1,h.α.2] : 0 ≤ v.c-v.α)]
    exact mul_le_mul_of_nonneg_right (by linarith only [h.c.2,h.α.1]) (norm_nonneg _)
  linarith only [hg,hi,hh,he,h.boundB m hd,norm_nonneg (negGrad F 0)]

lemma row_output (q : Params) (F : Smooth E) (j : Bool) :
    query F (branch q j) 2=(q.row j).out F := by
  have eq (B : E) : q.xC (negGrad F 0) B=(1+q.h+q.r) • negGrad F 0+q.b • B := by
    rw [Params.xC,Params.xB,add_smul (1+q.h)]
  cases j
  · exact eq _
  · exact eq _
