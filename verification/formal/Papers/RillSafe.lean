import Papers.RillFocus
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

lemma balance_bound {P Q T U L : ℝ*}
    (a₀ : 0≤P) (b₀ : 0≤Q) (c₀ : 0≤T) (h₀ : 0≤U) (h : Lim L)
    (he : (a:ℝ*)*P+Q+(a:ℝ*)*T+U≤L) : Lim P ∧ Lim Q ∧ Lim T ∧ Lim U := by
  have ha : 0<(a:ℝ*) := Hyperreal.coe_pos.mpr ap
  have J := mul_nonneg ha.le a₀
  have K := mul_nonneg ha.le c₀
  have h₁ := (h.near.div (const a) ap.ne').lim
  refine ⟨h₁.of_nn a₀ ?_,h.of_nn b₀ ?_,h₁.of_nn c₀ ?_,h.of_nn h₀ ?_⟩
  all_goals first | rw [le_div_iff₀ ha]; linarith only [a₀,b₀,c₀,h₀,J,K,he]
                  | linarith only [a₀,b₀,c₀,h₀,J,K,he]

namespace Batch
variable (D : Batch)

structure Safe (r : ℝ) : Prop where
  a₁ : Lim (D.aFee (bend r)/D.S)
  b₁ : Lim (D.bFee (bend r)/D.S)
  c₁ : Lim (D.cFee (bend r)/D.S)

lemma anchor : D.Safe 0 := by
  have he : D.site (bend 0)=D.ya := by funext i;simp [site,start,ya]
  have hh : D.aFee (bend 0)≤((35000000+200*U₀:ℝ):ℝ*)*D.coarse := by
    rw [aFee,he]
    exact lift_le (u:=fun i => fee (D.R i).F (D.R i).y 0)
      (v:=fun i => (35000000+200*U₀)*(D.R i).coarse) fun i => (D.ref i).ya
  have hc : D.cFee (bend 0)≤((70000000+200*U₀:ℝ):ℝ*)*D.coarse := by
    rw [cFee,he]
    exact lift_le (u:=fun i => Growth.gap (D.R i).F (D.R i).h (D.R i).C (D.R i).y)
      (v:=fun i => (70000000+200*U₀)*(D.R i).coarse) fun i => (D.ref i).yc
  refine ⟨((const (35000000+200*U₀)).lim.mul D.gross).of_nn
    (div_nonneg (D.aFee_nn _) D.Spos.le) ?_,((D.b_lim _).down D.Sn D.Spos).lim,
    ((const (70000000+200*U₀)).lim.mul D.gross).of_nn (div_nonneg (D.cFee_nn _) D.Spos.le) ?_⟩
  · rw [←mul_div_assoc];exact div_le_div_of_nonneg_right hh D.Spos.le
  rw [←mul_div_assoc];exact div_le_div_of_nonneg_right hc D.Spos.le
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
