import Papers.ContactNode
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)

def x0 (L : ℝ) := 1/(1+L)
def y0 := B.v/(L-1)

def arc (t : ℝ) : Node := ⟨t,B.F t,-x0 L+B.S t,B.y0+t*B.S t⟩
def bar (t : ℝ) : Node :=
  ⟨B.z,B.F B.z+p*t,-x0 L+B.S B.z+B.z*t,B.y0+B.z*B.S B.z+t⟩

def A := (B.arc (-B.z)).time p ℓ
def M := (B.arc B.z).time p ℓ

lemma zero : B.bar 0=B.arc B.z := by ext <;> simp [bar,arc]
lemma vp' : 0<B.v := B.run.hz.trans_le B.hv
lemma yp : 0<B.y0 := div_pos B.vp' (sub_pos.mpr B.hl)
include B
lemma lp : 0<L := zero_lt_one.trans B.hl

lemma xp : 0<x0 L := one_div_pos.mpr (by linarith [B.lp])

lemma xeq : (1+L)*x0 L=1 := by
  rw [x0,mul_one_div,div_self (by linarith [B.lp])]
lemma yeq : (L-1)*B.y0=B.v := mul_div_cancel₀ _ (sub_pos.mpr B.hl).ne'
lemma cone : (1+L)*(B.z*x0 L)≤(L-1)*B.y0 := by
  rw [B.yeq,mul_left_comm,B.xeq,mul_one]
  exact B.hv

lemma height : B.z*x0 L<B.y0 := by
  have h := mul_pos B.run.hz B.xp
  apply lt_of_mul_lt_mul_left _ B.lp.le
  linarith only [B.cone,h,B.yp]

lemma last : B.bar B.h=(B.arc (-B.z)).scale L (-1) := by
  ext <;> simp only [bar,arc,Node.scale]
  · ring
  · exact B.stopW
  · linear_combination B.stopX-B.xeq
  linear_combination B.stopY-B.yeq

lemma last_time : (B.bar B.h).time p ℓ=L*B.A := by rw [B.last,Node.shift,A]

lemma arc_time (t : ℝ) : (B.arc t).time p ℓ=(P ℓ B.S B.F t-ℓ*B.y0)/(p-ℓ) := by
  simp only [Node.time,arc,P]
  ring

lemma bar_time (t : ℝ) : (B.bar t).time p ℓ=B.M+t := by
  have := sub_pos.mpr B.run.gap
  simp only [M,arc,bar,Node.time]
  field_simp
  ring

lemma endpoints : B.M+B.h=L*B.A := by rw [← B.bar_time,B.last_time]

lemma dtime (ht : |t|<1) :
    HasDerivAt (fun s => (B.arc s).time p ℓ) (B.S t/w t) t := by
  simp_rw [B.arc_time]
  convert ((B.run.dP ht).sub_const (ℓ*B.y0)).div_const (p-ℓ) using 1 <;> first | rfl | (have := sub_pos.mpr B.run.gap;field_simp)

lemma faster (ht : t∈Ioo (-B.z) B.z) : 0<B.S t/w t :=
  div_pos (B.run.strict _ (Ioo_subset_Ioc_self ht)).1
    (wpos (B.run.inside_arc (Ioo_subset_Icc_self ht)))

lemma increasing : StrictMonoOn (fun s => (B.arc s).time p ℓ) (Icc (-B.z) B.z) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ h => (B.dtime (B.run.inside_arc h)).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  rw [(B.dtime (B.run.inside_arc (Ioo_subset_Icc_self ht))).deriv]
  exact B.faster ht

lemma ordered : B.A<B.M := by
  have h : -B.z<B.z := by linarith [B.run.hz]
  exact B.increasing (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
lemma space : B.M≤L*B.A := by rw [← B.endpoints];exact le_add_of_nonneg_right B.nn
lemma ap : 0<B.A := by
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr B.hl.le)
  linarith only [B.ordered,B.space]
end Seed
end PL01.Family.PG.Transfer
