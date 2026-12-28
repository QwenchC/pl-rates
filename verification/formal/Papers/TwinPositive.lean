import Papers.TwinSurplus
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

namespace EvenPair
variable (D₀ : EvenPair p i)
include D₀

lemma lead_pos : 0<leadA N p.val := by
  have hw := wt_pos (N:=N) (by have := D₀.len;omega)
  have hb := bpos D₀.len p.val
  have hc := widthL_pos D₀.pos
  have ht : 0<weight N*(weight N-1)-Core.width N p.val :=
    lt_of_lt_of_le (by positivity) D₀.fine.le
  rw [leadA]
  positivity

lemma room :
    edgeRate N p.val^2*widthL p < 4*(slopeK p/2)*leadA N p.val := by
  have hw := wt_pos (N:=N) (by have := D₀.len;omega)
  have hb := bpos D₀.len p.val
  have hc := widthL_pos D₀.pos
  have h : 0<1+widthL p := by positivity
  rw [edgeRate,slopeK,leadA]
  field_simp
  linear_combination D₀.fine

lemma choose :
    ∃ c : ℝ, 0≤c ∧ c< slopeK p/2 ∧ edgeRate N p.val^2*widthL p<4*c*leadA N p.val := by
  have h := mul_pos (show (0:ℝ)<4 by norm_num) D₀.lead_pos
  have hc := widthL_pos D₀.pos
  have e : edgeRate N p.val^2*widthL p/(4*leadA N p.val)< slopeK p/2 :=
    (div_lt_iff₀ h).mpr (by linarith only [D₀.room])
  obtain ⟨c,h₁,h₂⟩ := exists_between e
  exact ⟨c,le_trans (by positivity) h₁.le,h₂,by linarith only [(div_lt_iff₀ h).mp h₁]⟩

lemma positive (Z : Mat N) (he : 0<ε) (h : edgeRate N p.val^2*widthL p<4*c*leadA N p.val)
    (ht : (a,b)≠(0,0)) :
    0<a*(leadA N p.val*a-edgeRate N p.val*(b*tally Z p))+b^2*(c*units Z p+ε) := by
  have ha := D₀.lead_pos
  by_cases hb : b=0
  · subst b
    have e : a≠0 := fun h => ht (by rw [h])
    linarith only [mul_pos ha (sq_pos_of_ne_zero e)]
  have h₁ := mul_le_mul_of_nonneg_left (cauchy D₀.pos Z) (sq_nonneg (edgeRate N p.val))
  have h₂ := mul_le_mul_of_nonneg_right h.le (units_nn Z p)
  have h₃ : 0<4*leadA N p.val*(c*units Z p+ε)-edgeRate N p.val^2*tally Z p^2 := by
    linarith only [h₁,h₂,mul_pos ha he]
  apply pos_of_mul_pos_right _ (show 0≤4*leadA N p.val by positivity)
  linarith only [sq_nonneg (2*leadA N p.val*a-edgeRate N p.val*b*tally Z p),
    mul_pos (sq_pos_of_ne_zero hb) h₃]
end EvenPair

end PL01.Family.Coin.Fixed.Core.Star
