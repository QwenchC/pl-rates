import Papers.BankCover
import Papers.BankBoxG
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma coverG (D : Band q ℓ) (ha : 7/8 ≤ q) :
    Cover q ℓ (0) (1) (1) := by
  obtain ⟨x,hx,hxq⟩ := param (q:=q) (a:=7/8) (b:=1/8) ha
    (by linarith only [D.tq]) (by norm_num)

  obtain ⟨r,hr,hrl⟩ := D.large ha
  let P := fun s : ℝ => polG s (1-s)/100000
  let J := fun s : ℝ =>
    (106834)/100000*s^1+
    (-8065)/200000*s^2+
    (-145210)/300000*s^3+
    (417170)/400000*s^4+
    (-530300)/500000*s^5+
    (283361)/600000*s^6
  refine ⟨P,J,?_,?_,?_,?_⟩
  · unfold P;fun_prop
  · intro t
    have hd := (((((((hasDerivAt_const t ((106834)/100000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 1)).fun_add
      ((hasDerivAt_const t ((-8065)/200000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 2))).fun_add
      ((hasDerivAt_const t ((-145210)/300000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 3))).fun_add
      ((hasDerivAt_const t ((417170)/400000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 4))).fun_add
      ((hasDerivAt_const t ((-530300)/500000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 5))).fun_add
      ((hasDerivAt_const t ((283361)/600000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 6)))
    unfold J P polG
    convert! hd using 1
    norm_num
    ring
  · dsimp [J]
    norm_num
  intro y hy
  obtain ⟨z,hz,hyz⟩ := param (q:=y) (a:=-1) (b:=2) hy.1 (by linarith [hy.2]) (by norm_num)
  rw [add_comm,← sub_eq_add_neg] at hyz
  obtain ⟨hp,hs,hs',hu,hv⟩ := coords D.hq D.tq hy
  have signL' : 0 ≤ signL q ℓ y (0) (1)
      (polG ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5) := by
    rw [hrl,hxq,hyz]
    exact testGL hx hr hz
  have signH' : 0 ≤ signH q ℓ y (0) (1)
      (polG ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5) := by
    rw [hrl,hxq,hyz]
    exact testGH hx hr hz
  refine unsign (by positivity) ?_ ?_ signL' signH'
  · have scale (u v w : ℝ) : polG (u*w) (v*w) =
        polG u v/100000*(100000*w^5) := by
      unfold polG
      ring
    rw [hu,hv]
    exact scale _ _ _
  unfold P polG

  positivity

end PL01.Family.PG.Transfer.Seed.Bank.Cert
