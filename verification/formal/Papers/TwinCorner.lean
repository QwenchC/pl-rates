import Papers.TwinCompare
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

variable {ι : Type*} {L : Filter ι} {X : ι → RunSpace N} {h : ι → ℝ}

namespace Approach
variable (I : Approach L X h Z a b)
include I

lemma frozen_change (D : EvenPair p i) (K : Couple N p.val) (S : Device N i)
    (hz : triangular Z) (η : ℝ) :
    Tendsto (fun j => (cap S (0,(data K.toGerm i p η (X j)).2)-
      cap K.test (0,(data K.toGerm p.val p η (X j)).2))/h j) L
      (𝓝 (-2*(a*EvenPair.tilt N p.val+b*tally Z p)/(√2*widthB N p.val))) := by
  have h₁ := I.moved D K hz η
  have h₂ := I.mass_lim K.toGerm p η p.val
  have h₃ := (I.frozen K.toGerm D.prev S p η).add (I.frozen K.toGerm D.inside K.test p η)
  rw [D.cap_eq] at h₃
  have hp := bpos D.len p.val
  have he : √(2:ℝ)*widthB N p.val+√2*widthB N p.val≠0 := by positivity
  have hh := (((tendsto_const_nhds (x:=(-2:ℝ))).mul h₁).div h₂ (by norm_num)).div h₃ he
  have eq (x : ℝ) : -2*x/(1/2)/(√2*widthB N p.val+√2*widthB N p.val)=
      -2*x/(√2*widthB N p.val) := by ring
  rw [eq] at hh
  apply hh.congr'
  filter_upwards [I.cost_diff D K S η,h₃.eventually (eventually_ne_nhds he)] with j hj hn
  have eq' (a b c d e : ℝ) (h : a^2-b^2= -2*c/d) (hn : a+b≠0) :
      -2*(c/e)/d/(a+b)=(a-b)/e := by
    rw [div_eq_iff hn]
    linear_combination -h/e
  exact eq' _ _ _ _ _ hj hn

lemma cap_change (D : EvenPair p i) (K : Couple N p.val) (S : Device N i)
    (hz : triangular Z) (η : ℝ) :
    Tendsto (fun j => (cap S (data K.toGerm i p η (X j))-
      cap K.test (data K.toGerm p.val p η (X j)))/h j) L
      (𝓝 (-2*(a*EvenPair.tilt N p.val+b*tally Z p)/(√2*widthB N p.val))) := by
  have h₁ := I.lifted K.toGerm p η D.prev.le S
  have h₂ := I.lifted K.toGerm p η D.inside.le K.test
  have hh := (I.frozen_change D K S hz η).add (h₁.sub h₂)
  rw [sub_self,add_zero] at hh
  apply hh.congr'
  filter_upwards [I.right.eventually (D.reflection K.test S)] with j he
  rw [device_zero D.len D.prev,device_zero D.len D.inside,D.cap_eq,he]
  ring
end Approach

end PL01.Family.Coin.Fixed.Core.Star
