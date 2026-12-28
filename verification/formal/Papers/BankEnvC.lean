import Papers.BankCover
import Papers.BankBoxC
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma coverC (D : Band q ℓ) (ha : 5/8 ≤ q) (hb : q ≤ 7/8) :
    Cover q ℓ (1/2) (1) (5/6) := by
  obtain ⟨x,hx,hxq⟩ := param (q:=q) (a:=5/8) (b:=1/4) ha
    (by linarith only [hb]) (by norm_num)

  obtain ⟨r,hr,hrl⟩ := D.small
  let P := fun s : ℝ => polC s (1-s)/100000
  let J := fun s : ℝ =>
    (124093)/100000*s^1+
    (-168032)/200000*s^2+
    (194892)/300000*s^3+
    (-176148)/400000*s^4+
    (107994)/500000*s^5
  refine ⟨P,J,?_,?_,?_,?_⟩
  · unfold P;fun_prop
  · intro t
    have hd := ((((((hasDerivAt_const t ((124093)/100000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 1)).fun_add
      ((hasDerivAt_const t ((-168032)/200000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 2))).fun_add
      ((hasDerivAt_const t ((194892)/300000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 3))).fun_add
      ((hasDerivAt_const t ((-176148)/400000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 4))).fun_add
      ((hasDerivAt_const t ((107994)/500000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 5)))
    unfold J P polC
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
      (polC ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^4) := by
    rw [hrl,hxq,hyz]
    exact testCL hx hr hz
  have signH' : 0 ≤ signH q ℓ y (1/2) (1)
      (polC ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^4) := by
    rw [hrl,hxq,hyz]
    exact testCH hx hr hz
  refine unsign (by positivity) ?_ ?_ signL' signH'
  · have scale (u v w : ℝ) : polC (u*w) (v*w) =
        polC u v/100000*(100000*w^4) := by
      unfold polC
      ring
    rw [hu,hv]
    exact scale _ _ _
  unfold P polC

  positivity

end PL01.Family.PG.Transfer.Seed.Bank.Cert
