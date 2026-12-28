import Papers.RoofAdvance
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

lemma start_y (hk : 0<κ) : ∃ y : ℝ, 0<y ∧ y ≤ req κ y ∧ req κ y ≤ κ+2 ∧
    threshold κ y=share κ ∧ floorVal κ y=1 := by
  let y := √(2/(1+κ))
  have hy : y^2=2/(1+κ) := Real.sq_sqrt (by positivity)
  have hp : 0 < y := by unfold y;positivity
  refine ⟨y,hp,?_,?_,?_,?_⟩
  · unfold req;nlinarith
  · have hb : (req κ y)^2=2*(1+κ) := by unfold req;rw [mul_pow,hy];field_simp
    nlinarith only [hb,sq_nonneg κ,hk]
  · unfold threshold share;rw [hy];field_simp
  unfold floorVal;rw [hy];field_simp

structure Radius (κ q t y : ℝ) : Prop where
  pos : 0<y
  length : req κ y ≤ κ+2
  room : (req κ y)^2 < 2*κ*q
  height : threshold κ y=share κ^2*t
  output : floorVal κ y=share κ*t
  cut : threshold κ y ≤ t
  level : floorVal κ y ≤ 1

lemma radius (hk : 0<κ) (ht : 0<t) (hq : t<q) (hu : q≤1) : ∃ y, Radius κ q t y := by
  let y := √(2*κ*t)/(1+κ)
  have hy : y^2=2*κ*t/(1+κ)^2 := by
    unfold y;rw [div_pow,Real.sq_sqrt (by positivity)]
  have heq : (req κ y)^2=2*κ*t := by unfold req;rw [mul_pow,hy];field_simp
  have hf : floorVal κ y=share κ*t := by unfold floorVal share;rw [hy];field_simp
  have hh : threshold κ y=share κ^2*t := by unfold threshold share;rw [hy];field_simp
  refine ⟨y,by unfold y;positivity,?_,by rw [heq];gcongr,hh,hf,?_,?_⟩
  · nlinarith only [heq,sq_nonneg κ,hk,mul_le_of_le_one_right hk.le (hq.le.trans hu)]
  · rw [hh]
    exact mul_le_of_le_one_left ht.le (pow_le_one₀ (share_pos hk).le (share_lt hk).le)
  rw [hf]
  exact (mul_le_of_le_one_left ht.le (share_lt hk).le).trans (hq.le.trans hu)

lemma divide_step (ha : 0<a) (hr : 0<r) (hl : r<a*b) :
    ∃ q t, 0<t ∧ t<q ∧ q<b ∧ r<a*t := by
  obtain ⟨t,ht,ht'⟩ := exists_between ((div_lt_iff₀' ha).mpr hl)
  obtain ⟨q,hq,hq'⟩ := exists_between ht'
  exact ⟨q,t,(div_pos hr ha).trans ht,hq,hq',(div_lt_iff₀' ha).mp ht⟩

end PL01.Family.Oracle.Ill.Roof
