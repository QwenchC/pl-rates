import Papers.LaurelDual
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
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E}
open Interp

lemma dot_eq (p : Ix N) (δ x : ℝ) (A : Jet (Ix N)) (V : Star.Row N) :
    dotV (prices p δ x A).w V=chargeRate x A*δ*dotV (theta A) V := by
  simp only [prices,dotV,mul_sum,mul_assoc]

lemma charge_eq (p : Ix N) (δ x : ℝ) (A : Jet (Ix N)) (M : Mat N) :
    (∑ i,∑ j,(prices p δ x A).Q i j*M i j)=chargeRate x A/2*Saddle.charge M A := by
  simp only [prices,Saddle.charge,mul_sum,mul_assoc]

lemma Dual.identity (d : Dual p δ x A) (h : Fixed.State F δ) (D : Mat N) :
    F.f 0-output F (absolute (lift D)) N =
      earn x A+slackSum p δ x A F D+(prices p δ x A).cost D (record F D) := by
  have hn : 0 < N := by have := d.index; omega
  obtain ⟨P,hP⟩ := h.law.walk (sq_pos_of_pos d.scale)
  have hi := (prices p δ x A).collect D (record F D) (losses F D) (gram_record _ _).symmetric
  rw [sum_account hn,←sum_read hn,dot_eq,charge_eq] at hi
  change _= _ - earn x A*δ^2*account D (record F D) (losses F D) p -
    chargeRate x A*δ*dotV (theta A) (allGaps p.val D (record F D) (losses F D))-
    _ at hi
  have hu (y : ℝ) : chargeRate x A*(y/A.t*Saddle.total A.first)=earn x A*y := by
    have ht := d.time
    have hs := d.paid
    unfold chargeRate earn
    field_simp
  unfold slackSum spare invoice
  rw [mul_sub (chargeRate x A),hu,height_read hP h D d.index.le]
  unfold account at hi
  linarith only [hi]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
