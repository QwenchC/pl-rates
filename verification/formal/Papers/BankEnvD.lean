import Papers.BankCover
import Papers.BankBoxD
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma coverD (D : Band q ℓ) (ha : 3/4 ≤ q) (hb : q ≤ 7/8) :
    Cover q ℓ (0) (1) (1) := by
  obtain ⟨x,hx,hxq⟩ := param (q:=q) (a:=3/4) (b:=1/8) ha
    (by linarith only [hb]) (by norm_num)

  obtain ⟨r,hr,hrl⟩ := D.small
  let P := fun s : ℝ => polD x s (1-s)/100000
  let J := fun s : ℝ =>
    (114357+(-7523)*x)/100000*s^1+
    (-9850+(1340)*x)/200000*s^2+
    (-110420+(-28460)*x)/300000*s^3+
    (197450+(189350)*x)/400000*s^4+
    (-190190+(-285455)*x)/500000*s^5+
    (92480+(156560)*x)/600000*s^6
  refine ⟨P,J,?_,?_,?_,?_⟩
  · unfold P;fun_prop
  · intro t
    have hd := (((((((hasDerivAt_const t ((114357+(-7523)*x)/100000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 1)).fun_add
      ((hasDerivAt_const t ((-9850+(1340)*x)/200000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 2))).fun_add
      ((hasDerivAt_const t ((-110420+(-28460)*x)/300000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 3))).fun_add
      ((hasDerivAt_const t ((197450+(189350)*x)/400000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 4))).fun_add
      ((hasDerivAt_const t ((-190190+(-285455)*x)/500000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 5))).fun_add
      ((hasDerivAt_const t ((92480+(156560)*x)/600000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 6)))
    unfold J P polD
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
  have signL' : 0 ≤ signL q ℓ y (0) (1)
      (polD x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5) := by
    rw [hrl,hxq,hyz]
    exact testDL hx hr hz
  have signH' : 0 ≤ signH q ℓ y (0) (1)
      (polD x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^5) := by
    rw [hrl,hxq,hyz]
    exact testDH hx hr hz
  refine unsign (by positivity) ?_ ?_ signL' signH'
  · have scale (u v w : ℝ) : polD x (u*w) (v*w) =
        polD x u v/100000*(100000*w^5) := by
      unfold polD
      ring
    rw [hu,hv]
    exact scale _ _ _
  unfold P polD
  have ht := sub_nonneg.mpr hx.2
  have hx' := hx.1
  positivity

end PL01.Family.PG.Transfer.Seed.Bank.Cert
