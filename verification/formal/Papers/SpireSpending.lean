import Papers.SpireExtra
import Papers.SpireRead
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}
universe u₁
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {F : Smooth E} {P : E → ℝ → E}
open Interp

def room (k : ℕ) (δ : ℝ) (F : Smooth E) (A : Jet (Ix N)) (D : Mat N) :=
  Saddle.bound δ A (record F D) (allGaps k D (record F D) (losses F D))-high δ F D k^2/2
def margin (k : ℕ) (δ : ℝ) (F : Smooth E) (B : Slot N) (A : Jet (Ix N)) (D : Mat N) :=
  earn B*room k δ F A D+charges (losses F D) N/2
def tight (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) := earn B*allowance δ A≤1/2

namespace Point
variable (K : Point k δ B A) (hk : k<N) (hF : Fixed.State F δ)
include K hk hF
lemma space (D : Mat N) : 0≤room k δ F A D := by
  obtain ⟨P,W⟩ := hF.law.walk (sq_pos_of_pos K.price.pos)
  exact sub_nonneg.mpr (K.price.global (gram_record F D)
    (high_nn K.price.pos D F k) (test W K.price.pos D hk.le))

lemma margin_nn (D : Mat N) : 0≤ margin k δ F B A D := by
  exact add_nonneg (mul_nonneg K.earn_pos.le (K.space hk hF D))
    (div_nonneg (charges_nn (losses_nn hF K.price.pos D) _) (by norm_num))

lemma pay (D : Mat N) (h : tight δ B A) :
    earn B+margin k δ F B A D+remainder k δ B A D (record F D) ≤
      F.f 0-output F (absolute (lift D)) N := by
  obtain ⟨P,W⟩ := hF.law.walk (sq_pos_of_pos K.price.pos)
  have hp := losses_nn hF K.price.pos D
  have hm := allowance_le hk.le hp K.price.pos K.price.tp K.price.dp
    (fun i => (K.theta_pos i).le) D (record F D)
  have he : mult B*tariff k δ (Saddle.total B.1) A D (record F D)=
      earn B*(δ^2*debitAt k D (record F D)+Saddle.bound δ A (record F D) (gap k D (record F D))) := by
    rw [tariff,earn,←mul_assoc]
  have hs := K.earn_pos
  have hv := charges_nn hp N
  unfold margin room remainder
  rw [height_read W hF D hk.le,he,sum_read (by omega)]
  unfold tight at h
  linear_combination earn B*hm+charges (losses F D) N*h

lemma upper_scaled (h : tight δ B A) :
    earn B≤F.f 0-output F (absolute (lift (table B))) N := by
  have he := K.pay hk hF (table B) h
  rw [K.remainder_zero hk.le (gram_record F _).symmetric,add_zero] at he
  exact (le_add_of_nonneg_right (K.margin_nn hk hF _)).trans he

end Point

end PL01.Family.Coin.Fixed.Core.Star
