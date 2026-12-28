import Papers.PetalWestCost
import Papers.PetalEastCost
import Papers.PetalTogether
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def up (t : ℝ) := turn 1 g₀ (point 0 1 0) t
def bow (k b : ℝ) := joinAt b (arr₀ k b) up
def port (k b V : ℝ) := start V (bow k b)
def tilt (b t : ℝ) := cap 1 (max b t)/max b t

structure Landing (x y z k V b : ℝ) : Prop extends Hub x y z k V where
  side : 0<b
  width : 1/b^2=1+k^2
  target : x=b^2

namespace Landing
variable (E : Landing x y z k V b)
include E
lemma left : reach b (1/z)=V := by
  apply reach_eq E.side E.depth
  rw [E.width,E.radius,div_pow,one_pow]
lemma well : V<b := by
  rw [← E.left]
  exact reach_lt E.side (one_div_pos.mpr E.height)
lemma joint : reach 1 k=b := by
  exact reach_eq one_pos E.side (by rw [E.width];norm_num)
lemma ceil : b≤1 := by rw [← E.joint]; exact reach_le one_pos _
lemma match_top : cap 1 b=b*k := by rw [← E.joint,cap_reach one_pos E.nn]
lemma match_side : cap b b=0 := by simp [cap,div_self E.side.ne']
lemma connect : arr₀ k b b=up b := by
  ext i
  fin_cases i <;> simp [arr₀,up,turn,d₀,e₂,g₀,point,E.match_side,E.match_top]
lemma bend : Continuous (bow k b) :=
  (turn_cont _ _ _).if_le (turn_cont _ _ _) continuous_id' continuous_const
    (fun t ht => by change t=b at ht;rw [ht];exact E.connect)
lemma pick (hu : u≤b) : tilt b u=k := by
  rw [tilt,max_eq_left hu,E.match_top,mul_div_cancel_left₀ _ E.side.ne']
lemma flow : Continuous (tilt b) := by
  have c : Continuous (fun t => max b t) := continuous_const.max continuous_id'
  exact ((cap_cont 1).comp c).div c (fun _ => (E.side.trans_le (le_max_left _ _)).ne')
lemma falling : Antitone (tilt b) := by
  intro u v huv
  have h : max b u≤ max b v := max_le_max le_rfl huv
  have hp := E.side.trans_le (le_max_left b u)
  exact div_le_div₀ (sqrt_nonneg _) (cap_anti one_pos hp.le h) hp h

lemma xdir (u : ℝ) : bow k b u 0=u := by
  by_cases h : u≤b
  · rw [bow,join_left h,arr₀,turn_component]
    simp [d₀,e₂,point]
  rw [bow,join_right E.connect (le_of_not_ge h),up,turn_component]
  simp [g₀,point]
lemma ydir (u : ℝ) : bow k b u 1=tilt b u*u := by
  by_cases h : u≤b
  · rw [bow,join_left h,arr₀,turn_component,E.pick h]
    simp [d₀,e₂,point,mul_comm]
  have hu := E.side.trans (lt_of_not_ge h)
  rw [bow,join_right E.connect (le_of_not_ge h),up,turn_component,tilt,
    max_eq_right (le_of_not_ge h),div_mul_cancel₀ _ hu.ne']
  simp [g₀,point]
lemma zdir (u : ℝ) : 0≤bow k b u 2 := by
  by_cases h : u≤b
  · rw [bow,join_left h,arr₀,turn_component]
    simp [d₀,e₂,point,cap]
  rw [bow,join_right E.connect (le_of_not_ge h),up,turn_component]
  simp [g₀,point]
lemma cont (v : ℝ) : Continuous (port k b v) :=
  continuous_const.if_le E.bend continuous_id' continuous_const
    (fun t ht => by change t=v at ht;rw [ht])
end Landing
lemma port_eval (k b v u : ℝ) : port k b v u=bow k b (max u v) := by
  rcases le_total u v with h|h
  · rw [port,start_left h,max_eq_right h]
  rw [port,start_right h,max_eq_left h]

end PL01.Family.TwoQuery.Pattern
