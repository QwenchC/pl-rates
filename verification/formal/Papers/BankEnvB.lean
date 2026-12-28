import Papers.BankCover
import Papers.BankBoxB
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma coverB (D : Band q ℓ) (ha : 5/8 ≤ q) (hb : q ≤ 3/4) :
    Cover q ℓ (3-4*q) (1) (1-(3-4*q)/3) := by
  obtain ⟨x,hx,hxq⟩ := param (q:=q) (a:=5/8) (b:=1/8) ha
    (by linarith only [hb]) (by norm_num)

  obtain ⟨r,hr,hrl⟩ := D.small
  let P := fun s : ℝ => polB x s (1-s)/100000
  let J := fun s : ℝ =>
    (123571+(-8939)*x)/100000*s^1+
    (-150099+(135696)*x)/200000*s^2+
    (115194+(-189099)*x)/300000*s^3+
    (-31752+(98631)*x)/400000*s^4
  refine ⟨P,J,?_,?_,?_,?_⟩
  · unfold P;fun_prop
  · intro t
    have hd := (((((hasDerivAt_const t ((123571+(-8939)*x)/100000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 1)).fun_add
      ((hasDerivAt_const t ((-150099+(135696)*x)/200000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 2))).fun_add
      ((hasDerivAt_const t ((115194+(-189099)*x)/300000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 3))).fun_add
      ((hasDerivAt_const t ((-31752+(98631)*x)/400000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 4)))
    unfold J P polB
    convert! hd using 1
    norm_num
    ring
  · dsimp [J]
    norm_num
    linarith only [hx.1,hx.2,hxq]
  intro y hy
  obtain ⟨z,hz,hyz⟩ := param (q:=y) (a:=-1) (b:=2) hy.1 (by linarith [hy.2]) (by norm_num)
  rw [add_comm,← sub_eq_add_neg] at hyz
  obtain ⟨hp,hs,hs',hu,hv⟩ := coords D.hq D.tq hy
  have signL' : 0 ≤ signL q ℓ y (3-4*q) (1)
      (polB x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^3) := by
    rw [hrl,hxq,hyz]
    exact testBL hx hr hz
  have signH' : 0 ≤ signH q ℓ y (3-4*q) (1)
      (polB x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^3) := by
    rw [hrl,hxq,hyz]
    exact testBH hx hr hz
  refine unsign (by positivity) ?_ ?_ signL' signH'
  · have scale (u v w : ℝ) : polB x (u*w) (v*w) =
        polB x u v/100000*(100000*w^3) := by
      unfold polB
      ring
    rw [hu,hv]
    exact scale _ _ _
  unfold P polB
  have ht := sub_nonneg.mpr hx.2
  have hx' := hx.1
  positivity

end PL01.Family.PG.Transfer.Seed.Bank.Cert
