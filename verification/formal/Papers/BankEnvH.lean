import Papers.BankCover
import Papers.BankBoxH
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma coverH (D : Band q ℓ) (ha : 7/8 ≤ q) :
    Cover q ℓ (1/2) (1) (5/6) := by
  obtain ⟨x,hx,hxq⟩ := param (q:=q) (a:=7/8) (b:=1/8) ha
    (by linarith only [D.tq]) (by norm_num)

  obtain ⟨r,hr,hrl⟩ := D.large ha
  let P := fun s : ℝ => polH s (1-s)/100000
  let J := fun s : ℝ =>
    (107165)/100000*s^1+
    (-124016)/200000*s^2+
    (99378)/300000*s^3
  refine ⟨P,J,?_,?_,?_,?_⟩
  · unfold P;fun_prop
  · intro t
    have hd := ((((hasDerivAt_const t ((107165)/100000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 1)).fun_add
      ((hasDerivAt_const t ((-124016)/200000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 2))).fun_add
      ((hasDerivAt_const t ((99378)/300000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 3)))
    unfold J P polH
    convert! hd using 1
    norm_num
    ring
  · dsimp [J]
    norm_num
  intro y hy
  obtain ⟨z,hz,hyz⟩ := param (q:=y) (a:=-1) (b:=2) hy.1 (by linarith [hy.2]) (by norm_num)
  rw [add_comm,← sub_eq_add_neg] at hyz
  obtain ⟨hp,hs,hs',hu,hv⟩ := coords D.hq D.tq hy
  have signL' : 0 ≤ signL q ℓ y (1/2) (1)
      (polH ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2) := by
    rw [hrl,hxq,hyz]
    exact testHL hx hr hz
  have signH' : 0 ≤ signH q ℓ y (1/2) (1)
      (polH ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2) := by
    rw [hrl,hxq,hyz]
    exact testHH hx hr hz
  refine unsign (by positivity) ?_ ?_ signL' signH'
  · have scale (u v w : ℝ) : polH (u*w) (v*w) =
        polH u v/100000*(100000*w^2) := by
      unfold polH
      ring
    rw [hu,hv]
    exact scale _ _ _
  unfold P polH

  positivity

end PL01.Family.PG.Transfer.Seed.Bank.Cert
