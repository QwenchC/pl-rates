import Papers.TwinCorner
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

def leadA (N k : ℕ) :=
  4*weight N^3*(weight N*(weight N-1)-Core.width N k)/widthB N k^2

lemma cost_identity (hn : 2≤N) (k : ℕ) (a b : ℝ) :
    2*weight N^2*((-2*(a*EvenPair.tilt N k+b)/(√2*widthB N k))*(√2+√2)/2-
      a*(2*weight N))=leadA N k*a-edgeRate N k*b := by
  have hp := bpos hn k
  have hr : 0<√(2:ℝ) := by positivity
  rw [EvenPair.tilt,leadA,edgeRate]
  field_simp
  linear_combination -4*a*weight N^3*(bsq hn k)

namespace Approach
variable (I : Approach L X h Z a b)
include I

theorem surplus_rate (D : EvenPair p i) (K : Couple N p.val) (S : Device N i)
    (hz : triangular Z) (η : ℝ) :
    Tendsto (fun j => earn (K.block (X j).1.1)*surplus K S p η (X j)/h j) L
      (𝓝 (leadA N p.val*a-edgeRate N p.val*(b*tally Z p))) := by
  have h₁ := (time_cont S K.hn).tendsto.comp (I.all K.toGerm p η i)
  have h₂ := (time_cont K.test K.hn).tendsto.comp (I.all K.toGerm p η p.val)
  have he := (earn_cda K.analytic).continuousAt.tendsto.comp I.small
  rw [time_origin S K.hn] at h₁
  rw [time_origin K.test K.hn] at h₂
  rw [K.initial_eq,earn_ref K.npos] at he
  have h₃ := ((I.cap_change D K S hz η).mul (h₁.add h₂)).div_const 2
  have hv := he.mul (h₃.sub (I.first.mul (I.rowcost_lim D K)))
  rw [cost_identity K.hn] at hv
  apply hv.congr'
  filter_upwards with j
  simp only [Function.comp_apply,surplus,center_cost K D.pred]
  ring
end Approach

end PL01.Family.Coin.Fixed.Core.Star
