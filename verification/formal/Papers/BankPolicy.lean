import Papers.BankBlend
import Papers.BankEnvS
import Papers.BankEnvA
import Papers.BankEnvB
import Papers.BankEnvC
import Papers.BankEnvD
import Papers.BankEnvG
import Papers.BankEnvH
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma free (D : Band q ℓ) (hq : 3/4 ≤ q) : Cover q ℓ 0 1 1 := by
  rcases le_total q (7/8) with e|e
  · exact coverD D hq e
  exact coverG D e

lemma flat (D : Band q ℓ) (hq : 5/8 ≤ q) : Cover q ℓ (1/2) 1 (5/6) := by
  rcases le_total q (7/8) with e|e
  · exact coverC D hq e
  exact coverH D e

lemma flex (D : Band q ℓ) (hq : 5/8 ≤ q) (hh : 0 ≤ h)
    (he : 3-4*q ≤ h) (hu : h ≤ 1/2) : Cover q ℓ h 1 (1-h/3) := by
  have hf := flat D hq
  rw [show (5:ℝ)/6=1-(1/2)/3 by norm_num] at hf
  rcases le_total q (3/4) with e|e
  · exact blend D one_pos (coverB D hq e) hf he hu
  exact blend D one_pos (by simpa using free D e) hf hh hu

lemma chooseLine (D : Band q ℓ) (hm : m ≤ 1) (hs : m ≤ 41/32*q) :
    ∃ M, m ≤ M ∧ M ≤ 1 ∧ Cover q ℓ 0 M 1 := by
  rcases le_total q (3/4) with e|e
  · exact ⟨_,hs,by linarith only [e],coverS D e⟩
  exact ⟨_,hm,le_rfl,free D e⟩

lemma chooseRound (D : Band q ℓ) (hh : 0 ≤ h) (he : 3-4*q ≤ h)
    (ha : q ≤ 5/8 → k ≤ 101/200-14/25*q) (hb : 5/8 ≤ q → k ≤ 1/6)
    (hc : 5/8 ≤ q → k ≤ h/3) :
    ∃ H b, 0 ≤ H ∧ H ≤ h ∧ b ≤ 1-k ∧ Cover q ℓ H 1 b := by
  rcases le_total q (5/8) with e|e
  · exact ⟨_,_,by linarith only [e],he,sub_le_sub_left (ha e) 1,coverA D e⟩
  rcases le_total h (1/2) with u|u
  · exact ⟨_,_,hh,le_rfl,sub_le_sub_left (hc e) 1,flex D e hh he u⟩
  exact ⟨1/2,5/6,by norm_num,u,by linarith only [hb e],flat D e⟩

end PL01.Family.PG.Transfer.Seed.Bank.Cert
