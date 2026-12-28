import Papers.BankCover
import Papers.BankBoxS
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma coverS (D : Band q ℓ) (hb : q ≤ 3/4) :
    Cover q ℓ (0) (41/32*q) (1) := by
  obtain ⟨x,hx,hxq⟩ := param (q:=q) (a:=0) (b:=3/4) D.hq.le
    (by linarith only [hb]) (by norm_num)
  rw [zero_add] at hxq
  obtain ⟨r,hr,hrl⟩ := D.small
  let P := fun s : ℝ => polS s (1-s)/100000
  let J := fun s : ℝ =>
    (120754)/100000*s^1+
    (-76526)/200000*s^2+
    (44519)/300000*s^3
  refine ⟨P,J,?_,?_,?_,?_⟩
  · unfold P;fun_prop
  · intro t
    have hd := ((((hasDerivAt_const t ((120754)/100000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 1)).fun_add
      ((hasDerivAt_const t ((-76526)/200000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 2))).fun_add
      ((hasDerivAt_const t ((44519)/300000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 3)))
    unfold J P polS
    convert! hd using 1
    norm_num
    ring
  · dsimp [J]
    norm_num
  intro y hy
  obtain ⟨z,hz,hyz⟩ := param (q:=y) (a:=-1) (b:=2) hy.1 (by linarith [hy.2]) (by norm_num)
  rw [add_comm,← sub_eq_add_neg] at hyz
  obtain ⟨hp,hs,hs',hu,hv⟩ := coords D.hq D.tq hy
  have signL' : 0 ≤ signL q ℓ y (0) (41/32*q)
      (polS ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2) := by
    rw [hrl,hxq,hyz]
    exact testSL hx hr hz
  have signH' : 0 ≤ signH q ℓ y (0) (41/32*q)
      (polS ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^2) := by
    rw [hrl,hxq,hyz]
    exact testSH hx hr hz
  refine unsign (by positivity) ?_ ?_ signL' signH'
  · have scale (u v w : ℝ) : polS (u*w) (v*w) =
        polS u v/100000*(100000*w^2) := by
      unfold polS
      ring
    rw [hu,hv]
    exact scale _ _ _
  unfold P polS

  positivity

end PL01.Family.PG.Transfer.Seed.Bank.Cert
