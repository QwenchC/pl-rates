import Papers.LaurelLinear
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}

namespace Mass
variable (m : Mass N)

lemma collect (D M : Mat N) (h : ℕ → ℝ) (hs : symm M) :
    m.cost D M+m.paid h =
      account D M h (Fin.last N)-M (Fin.last N) (Fin.last N)/2-
      m.α*account D M h m.pivot-
      dotV m.w (allGaps m.pivot.val D M h)-
      ∑ i,∑ j,m.Q i j*M i j := by
  have hd (i : Ix N) :
      (∑ j,m.raw D i j*M i j) =
      m.ζ i*addRow D M h i-m.ζ i*localLoss h i-(∑ j,stop i j*M i j)-
        m.w i*(allGaps m.pivot.val D M h i-(account D M h i-account D M h m.pivot))-
        ∑ j,m.Q i j*M i j := by
    rw [gap_entry,add_sub_cancel_left]
    simp only [raw,sub_mul,mul_assoc (m.ζ i),mul_assoc (m.w i),sum_sub_distrib,
      ←mul_sum,sum_entry D M h]
    ring
  rw [m.fold D hs]
  simp only [hd,sum_sub_distrib,mul_sub,m.tails,paid,dotV,sum_stop]
  ring
end Mass

lemma sum_account (hN : 0 < N) (D M : Mat N) (h : ℕ → ℝ) :
    account D M h (Fin.last N)-M (Fin.last N) (Fin.last N)/2=meanLoss D M+charges h N := by
  have ht : lift M N N=M (Fin.last N) (Fin.last N) := lift_val M (Fin.last N) (Fin.last N)
  rw [account,meanLoss,score_eq hN,debitAt,Fin.val_last,ht]
  ring

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
