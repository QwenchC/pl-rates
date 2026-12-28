import Papers.BankCover
import Papers.BankBoxA
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma coverA (D : Band q ℓ) (hb : q ≤ 5/8) :
    Cover q ℓ (3-4*q) (1) (1-(101/200-14/25*q)) := by
  obtain ⟨x,hx,hxq⟩ := param (q:=q) (a:=0) (b:=5/8) D.hq.le
    (by linarith only [hb]) (by norm_num)
  rw [zero_add] at hxq
  obtain ⟨r,hr,hrl⟩ := D.small
  let P := fun s : ℝ => polA x s (1-s)/100000
  let J := fun s : ℝ =>
    (200490+(6858)*x)/100000*s^1+
    (-1552743+(307530)*x)/200000*s^2+
    (8342748+(-1920420)*x)/300000*s^3+
    (-30455628+(9057216)*x)/400000*s^4+
    (75829194+(-28812168)*x)/500000*s^5+
    (-128601144+(59168970)*x)/600000*s^6+
    (145974780+(-77497224)*x)/700000*s^7+
    (-105980904+(62631756)*x)/800000*s^8+
    (44438445+(-28478403)*x)/900000*s^9+
    (-8176772+(5574812)*x)/1000000*s^10
  refine ⟨P,J,?_,?_,?_,?_⟩
  · unfold P;fun_prop
  · intro t
    have hd := (((((((((((hasDerivAt_const t ((200490+(6858)*x)/100000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 1)).fun_add
      ((hasDerivAt_const t ((-1552743+(307530)*x)/200000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 2))).fun_add
      ((hasDerivAt_const t ((8342748+(-1920420)*x)/300000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 3))).fun_add
      ((hasDerivAt_const t ((-30455628+(9057216)*x)/400000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 4))).fun_add
      ((hasDerivAt_const t ((75829194+(-28812168)*x)/500000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 5))).fun_add
      ((hasDerivAt_const t ((-128601144+(59168970)*x)/600000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 6))).fun_add
      ((hasDerivAt_const t ((145974780+(-77497224)*x)/700000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 7))).fun_add
      ((hasDerivAt_const t ((-105980904+(62631756)*x)/800000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 8))).fun_add
      ((hasDerivAt_const t ((44438445+(-28478403)*x)/900000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 9))).fun_add
      ((hasDerivAt_const t ((-8176772+(5574812)*x)/1000000 : ℝ)).fun_mul ((hasDerivAt_id' t).fun_pow 10)))
    unfold J P polA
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
      (polA x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^9) := by
    rw [hrl,hxq,hyz]
    exact testAL hx hr hz
  have signH' : 0 ≤ signH q ℓ y (3-4*q) (1)
      (polA x ((1+q)*(1+y)) ((1-q)*(1-y))) (100000*(2*(1+q*y))^9) := by
    rw [hrl,hxq,hyz]
    exact testAH hx hr hz
  refine unsign (by positivity) ?_ ?_ signL' signH'
  · have scale (u v w : ℝ) : polA x (u*w) (v*w) =
        polA x u v/100000*(100000*w^9) := by
      unfold polA
      ring
    rw [hu,hv]
    exact scale _ _ _
  unfold P polA
  have ht := sub_nonneg.mpr hx.2
  have hx' := hx.1
  positivity

end PL01.Family.PG.Transfer.Seed.Bank.Cert
