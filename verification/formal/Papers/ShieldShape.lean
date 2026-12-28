import Papers.ShieldCompare
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Arena
variable (f : Arena E q ε ω R)

lemma root_active (h : f.Small z) : f.Active (f.A+z) 1 0 := by
  refine ⟨right_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr f.h.R.le,?_,?_,fun hi => (lt_irrefl _ hi).elim⟩
  · simp [pay,plane,combine]
  intro r hr
  have ha := f.anchor h (le_refl 0) (by simpa using f.law.ep.le : 0*q.x ≤ ε) hr
  simpa [pay,plane,combine] using ha

lemma center_pay (h : f.Small z) : f.pay (f.A+z) 1 0= -q.x/2 := by
  simpa only [zero_smul,zero_add,zero_mul,sub_zero,h.ax] using f.anchor_pay (l:=0) (z:=z)

lemma side_bound (hl : 0 ≤ l) (hc : 0 ≤ c) (hs : f.Small (c • V))
    (h : f.Active (f.base (l • f.A+V) c i r) i r) :
    ⟪f.A,f.A⟫ ≤ ⟪f.A,f.base (l • f.A+V) c i r⟫ := by
  let Y := f.base (l • f.A+V) c i r
  let U := f.mix i r
  let P := Y-(f.A+c • V)
  have he : P=c • (l • f.A+(U-f.A)) := by
    unfold P Y base tip U
    module
  have hh : ⟪U-f.A,P⟫ ≤ 0 := by
    simpa only [Frame.mix,one_smul,sub_self,zero_smul,add_zero] using! h.mono (f.root_active hs)
  have hm : ‖P‖^2 ≤ c*l*⟪f.A,P⟫ := by
    rw [←real_inner_self_eq_norm_sq]
    conv_lhs => lhs;rw [he]
    rw [real_inner_smul_left,inner_add_left,real_inner_smul_left]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hc hh]
  have hx : 0 ≤ ⟪f.A,P⟫ := by
    rcases (mul_nonneg hc hl).eq_or_lt with hv|hv
    · rw [←hv,zero_mul] at hm
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hm (sq_nonneg _))),inner_zero_right]
    exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hm) hv
  unfold P Y at hx
  rw [inner_sub_right,inner_add_right f.A f.A,hs.ax,add_zero] at hx
  exact sub_nonneg.mp hx

lemma energy_bound (hl : 0 ≤ l) (hc : c ∈ Icc (0:ℝ) 1) (hs : f.Small (c • V))
    (h : f.Active (f.base (l • f.A+V) c i r) i r) :
    f.pay (f.base (l • f.A+V) c i r) i r ≤ 0 := by
  let U := f.mix i r
  have ha : 0 ≤ ⟪U,f.A⟫ := by
    rw [show U=f.mix i r from rfl,Frame.mix,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      f.axes.aa,f.TA]
    exact add_nonneg (mul_nonneg h.unit.1 f.h.x.le) (mul_nonneg (sub_nonneg.mpr h.unit.2)
      (mul_nonneg h.range.1 (div_nonneg f.h.x.le f.h.m.le)))
  have ht : ⟪U,f.A⟫-⟪U,U⟫ ≤ q.x/2 := by
    have hh := sq_nonneg ‖U-f.A‖
    rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_comm U f.A,f.axes.aa] at hh
    have hu := sq_nonneg ‖U‖
    rw [←real_inner_self_eq_norm_sq] at hu
    linarith only [hh,hu]
  have he := h.earlier (f.root_active hs)
  rw [f.center_pay hs,show f.base (l • f.A+V) c i r-(f.A+c • V)=
    c • (l • f.A+(U-f.A)) by unfold base tip U;module] at he
  rw [real_inner_smul_right,inner_add_right,real_inner_smul_right,inner_sub_right] at he
  change f.pay _ i r ≤ -q.x/2-c*(l*⟪U,f.A⟫+(⟪U,U⟫-⟪U,f.A⟫)) at he
  linarith only [he,mul_le_mul_of_nonneg_left ht hc.1,
    mul_le_mul_of_nonneg_right hc.2 f.h.x.le,mul_nonneg hc.1 (mul_nonneg hl ha)]

end Arena

end Arc.Shield

end Coin.Trails
end PL01.Family
