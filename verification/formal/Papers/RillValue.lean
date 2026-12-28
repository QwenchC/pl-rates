import Papers.RillProgram
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def wind := -st ((len D.z^2-K)/D.S^2)
def ceiling := D.wind-D.ell-D.ell₂+m*(D.u₁+D.u₃)+Noise.n*D.u₂

lemma wind_lim : Near (((K:ℝ*)-len D.z^2)/D.S^2) D.wind := by
  rw [←neg_sub,neg_div];exact D.limit_z.near.neg

theorem payoff : Near D.price D.ceiling := by
  have h := ((D.wind_lim.sub D.l_lim.near).sub D.l₂_lim.near).sub
    ((((const W).mul D.u₁_lim).add D.u₂_lim).add ((const W).mul D.u₃_lim))
  apply (h.also (show _=D.price by rw [price,D.sum_fee];ring)).reval
  rw [ceiling,ell,ell₂,m,Noise.n]
  ring
end Batch

namespace Batch
variable {D : Batch} (F : D.Beam r v)

namespace Beam

lemma spent_lim : Near F.spent (a*F.sA+F.sB+a*F.sC) := by
  have h := F.bounded (D.safe r)
  exact (((const a).mul h.1.near).add h.2.1.near).add ((const a).mul h.2.2.1.near)

lemma due_lim : Near (due D r) (a*D.mass r) := by
  have he := (((const a).mul (D.a_bend r)).plus (D.b_bend r)).add ((const a).mul (D.c_bend r))
  apply he.reval
  rw [mass]
  ring

lemma wind_up :
    D.wind≤D.g*(K*v+2*W*a*D.mass r/v)-2*(a*F.sA+F.sB+a*F.sC)-F.wSq := by
  have hh := F.spent_lim.sub ((D.taxLimit F.pos).mul (due_lim (D:=D) (r:=r))) |>.add
    ((const W).mul (D.marked r v))
  have he := (two.mul (hh.also (show _=F.tally by rw [F.total];ring))).add
    (show Near (len F.drift^2) F.wSq by rw [←dot_sq];exact F.sq_w)
  have ha := he.le (D.limit_z.near.add ((const K).mul (D.en_small r))) F.step
  rw [wind]
  unfold K at *
  linear_combination ha

lemma pay_over :
    F.overhead≤D.ell₂+2*F.sB+2*a*F.sC+F.wSq+m*(D.c-D.u₃) := by
  have hc := D.third_le
  have hu : a≤W := by linarith only [Wl,au]
  have h₀ := mul_le_mul_of_nonneg_right hu (mul_nonneg (mul_pos xp yp).le (sub_nonneg.mpr hc))
  have h₁ : (F.sC+a*D.ell₂)/W≤2*a*F.sC+D.ell₂ := by
    have hw : 1≤2*a*W := by linarith only [aW,ap]
    rw [div_le_iff₀ wp]
    linarith only [mul_le_mul_of_nonneg_right hu D.ell₂_nn,mul_le_mul_of_nonneg_right hw F.snC]
  have h₂ : F.wSq/(2*a*W)≤F.wSq := by
    rw [div_le_iff₀ (mul_pos (mul_pos two_pos ap) wp),wSq]
    linarith only [mul_le_mul_of_nonneg_right (show 1≤2*a*W by linarith only [aW,ap])
      (sq_nonneg (st (len F.drift)))]
  rw [overhead,m,refund]
  linarith only [h₀,h₁,h₂,F.snB]

theorem upper :
    D.ceiling≤D.g*(K*v+2*W*a*D.mass r/v)+gain D.c F.plan-F.plan.fee-2*a*F.plan.α := by
  simp only [ceiling,gain,plan]
  linarith only [F.pay_over,F.wind_up]
end Beam
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
