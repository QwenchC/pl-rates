import Papers.MirrorPositive
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma identity_bound (D : Domain p ℓ) (ht : |t|<1) :
    0<w t+p*rwgt ℓ t+3*t*(1-ℓ)*t/n ℓ t-t^2 := by
  have hw := wpos ht
  have hn := npos D.lt ht
  have h1 := mul_pos (sub_pos.mpr D.gap) hw
  have h2 := mul_nonneg (show 0≤1+ℓ by linarith only [D.hl]) (sq_nonneg (w t))
  have h3 := mul_nonneg (mul_nonneg (sub_pos.mpr D.lt).le (sq_nonneg t))
    (show 0≤3-t^2 by unfold w at hw;linarith)
  rw [rwgt]
  field_simp
  unfold w n at *
  linarith only [h1,h2,h3]

lemma deriv_line (ht : t∈B.arcSet) (hr : B.S B.z<1)
    (ht' : 0≤ t) (he : T t=t)
    (ho : Ω p ℓ T t=B.U T t*(B.back T c t-B.j T t)) : deriv T t-1<0 := by
  have he' := identity_bound B.run.toDomain (B.run.inside_arc ht)
  have h := room ht hr
  have hj : 0<B.j T t := by
    rw [j,he,← sq]
    exact div_pos h.hw (sub_pos.mpr h.angle)
  have hb : B.back T c t=0 := by rw [back,he,sub_self,zero_div]
  have hu : 0<B.U T t := add_pos_of_pos_of_nonneg h.rv_pos
    (mul_nonneg h.hs (he.symm ▸ ht'))
  rw [hb,Ω,he] at ho
  apply neg_of_mul_neg_left _ h.hw.le
  linarith only [mul_pos hu hj,he',ho]

end PL01.Family.PG.Transfer.Seed.Mirror
