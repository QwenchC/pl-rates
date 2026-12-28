import Papers.FlintAccount
import Papers.FlintReduce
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

lemma profit (R : Tune N L t)
    (U : Duo T q δ L (long t δ) (short t δ) F X D H) :
    2*earn (K₀.block δ)+2*reward t L*δ^6≤proceeds F D+proceeds F H := by
  have hd := U.data.dt
  have hl := U.data.lp
  have h := R.reduce_cross hd U.data.lim U.loss_pos (penalty_nn N L (short t δ) (weight F D p)) U.two_sides
  have hm := R.reduce_loss hd hl U.favor_ge
  have hv := R.reduce_reward hd hl U.weight_ge U.favor_ge
  linarith only [h,hm,hv,U.receipts]

lemma win_scaled (W : Window T q δ L) (he : 0<p.val) (R : Tune N L t)
    (hF : Fixed.State F δ) :
    2*earn (K₀.block δ)+2*reward t L*δ^6≤
      proceeds F (side K₀ q δ (long t δ) (short t δ))+
      proceeds F (side K₀ q δ (long t δ) (-short t δ)) := by
  obtain ⟨X,hx⟩ := hF.law.walk (sq_pos_of_pos W.dt)
  obtain ⟨h₁,h₂⟩ := parameter_order R.tp R.one W.dt W.lim
  exact profit (T:=T) (X:=X) (q:=q) R
    ⟨⟨W,hF,hx⟩,he,short_pos R.tp W.dt,h₂,long_pos R.tp W.dt,h₁,rfl,rfl⟩

end PL01.Family.Coin.Fixed.Core.Star.Fair
