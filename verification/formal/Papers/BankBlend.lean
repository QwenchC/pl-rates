import Papers.BankBand
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
variable {q ℓ y h m a b w s x r z u v k c d g : ℝ}

lemma cross (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : k ≤ c*a) (hd : k ≤ d*b) : 2*k ≤ c*b+d*a := by
  have hp := pos_of_mul_pos_left (hk.trans_le hc) ha
  have hr := pos_of_mul_pos_left (hk.trans_le hd) hb
  rcases le_total a b with e|e <;> rcases le_total c d with f|f
  · linarith only [hc,mul_le_mul_of_nonneg_left e hp.le,mul_le_mul_of_nonneg_right f ha]
  · linarith only [hc,hd,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f)]
  · linarith only [hc,hd,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr f)]
  linarith only [hd,mul_le_mul_of_nonneg_left e hr.le,mul_le_mul_of_nonneg_right f hb]

lemma convex_pay (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : k ≤ c*a) (hd : k ≤ d*b) (hx : x∈Icc (0:ℝ) 1)
    (he : g=(1-x)*c+x*d) : k ≤ g*((1-x)*a+x*b) := by
  rw [he]
  have hu := sub_nonneg.mpr hx.2
  have ht := hx.1
  linear_combination (1-x)^2*hc+x^2*hd+x*(1-x)*cross hk ha hb hc hd

lemma mix_pay (D : Box q ℓ y) (hm : 0 < m)
    (ha : ClearAt q ℓ y a m u) (hb : ClearAt q ℓ y b m v)
    (hx : x∈Icc (0:ℝ) 1) : ClearAt q ℓ y ((1-x)*a+x*b) m ((1-x)*u+x*v) := by
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) ha.1) (mul_nonneg hx.1 hb.1),
    convex_pay (mul_pos (D.nr hm) D.dl) ha.1 hb.1 ha.2.1 hb.2.1 hx ?_,
    convex_pay (mul_pos (D.nr hm) D.dh) ha.1 hb.1 ha.2.2 hb.2.2 hx ?_⟩
  · unfold lowL;ring
  unfold lowH;ring

lemma blend (D : Band q ℓ) (hm : 0 < m)
    (ha : Cover q ℓ a m (1-a/3)) (hb : Cover q ℓ b m (1-b/3))
    (hl : a ≤ h) (hu : h ≤ b) : Cover q ℓ h m (1-h/3) := by
  rcases hl.eq_or_lt with e|e
  · rwa [← e]
  obtain ⟨x,hx,he⟩ := param (q:=h) (a:=a) (b:=b-a) hl (by linarith) (by linarith)
  have hf : h=(1-x)*a+x*b := by linarith only [he]
  obtain ⟨P,J,cP,dJ,eJ,fP⟩ := ha
  obtain ⟨Q,K,cQ,dK,eK,fQ⟩ := hb
  refine ⟨fun s => (1-x)*P s+x*Q s,fun s => (1-x)*J s+x*K s,by fun_prop,
    fun t => ((dJ t).const_mul (1-x)).fun_add ((dK t).const_mul x),?_,?_⟩
  · linarith only [hf,mul_le_mul_of_nonneg_left eJ (sub_nonneg.mpr hx.2),
      mul_le_mul_of_nonneg_left eK hx.1]
  intro y hy
  rw [hf]
  exact mix_pay ⟨D,hy⟩ hm (fP y hy) (fQ y hy) hx

end PL01.Family.PG.Transfer.Seed.Bank.Cert
