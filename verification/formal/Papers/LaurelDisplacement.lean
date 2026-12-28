import Papers.LaurelPrefix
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

def Y (D : Mat N) (p j : Ix N) :=
  (if j ≤ p then (1:ℝ) else 0) + subtotal p (fun i => if j < i then D i j else 0)

lemma position (D M : Mat N) (p q : Ix N) :
    mark (lift D) (lift M) p.val q.val=∑ j, Y D p j*M q j := by
  rw [mark_eq]
  simp only [Y,subtotal,firstSum,add_mul,ite_mul,one_mul,zero_mul,sum_mul,
    sum_add_distrib]
  have he : ∀ i, (if i ≤ p then M q i+(∑ j,if j < i then D i j*M q j else 0) else 0) =
      (if i ≤ p then M q i else 0) +
      (∑ j,if i ≤ p then (if j < i then D i j*M q j else 0) else 0) := by
    intro i
    by_cases hu : i ≤ p <;> simp [hu]
  simp only [he,sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

lemma gap_entry (D M : Mat N) (h : ℕ → ℝ) (p q : Ix N) :
    allGaps p.val D M h q=account D M h q-account D M h p+
      ∑ j, (Y D p j-Y D q j)*M q j := by
  simp only [allGaps,paid,Core.residual,account,debitAt,sub_mul,sum_sub_distrib,
    ←position]
  ring

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
