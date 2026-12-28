import Papers.FlintRow
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

def proceeds (F : Smooth E) (D : Mat N) := F.f 0-output F (absolute (lift D)) N

lemma Play.balance (S : Play T q δ L F X) (h : D=side K₀ q δ β τ) :
    earn (K₀.block δ)+space K₀ δ F D+β*(δ*favor K₀ p q δ (record F D)-
      crossing (K₀.scheme δ) p q (record F D))+τ*bill K₀ δ (record F D)≤proceeds F D := by
  have h₁ := S.data.pt.pay K₀.hk S.law D S.data.tight
  have he := (gram_record F D).symmetric
  have h₂ := S.data.pt.increment K₀.hk he (β • tweak K₀ p q δ+τ • row p (K₀.scheme δ))
  change remainder _ _ _ _ (side K₀ q δ β τ) _=_ at h₂
  rw [←h,combine,gain K₀ S.data.pt S.data.det S.data.lt he] at h₂
  rw [h₂] at h₁
  rwa [add_assoc (earn _+_),bill,space,proceeds]

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma same_favor : favor K₀ p q δ (record F D)=favor K₀ p q δ (record F H) := by
  unfold favor
  refine sum_congr rfl fun j _ => ?_
  split
  next h => rw [(gram_record F D) j j,(gram_record F H) j j,U.pair h]
  rfl

lemma receipts :
    2*earn (K₀.block δ)+joint K₀ δ F D H+2*β*δ*favor K₀ p q δ (record F D)
      -β*(crossing (K₀.scheme δ) p q (record F D)+crossing (K₀.scheme δ) p q (record F H))
      -L*penalty N L τ (weight F D p) ≤ proceeds F D+proceeds F H := by
  have hp := U.toPlay.balance U.plus
  have hm := U.toPlay.balance U.minus
  rw [←U.same_favor] at hm
  rw [joint]
  linarith only [hp,hm,U.bill_loss]
end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
