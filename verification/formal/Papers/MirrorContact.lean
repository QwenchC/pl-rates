import Papers.MirrorEnvelope
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma aff_rv (D : B.Radial ∨ B.Straight) (hl : ℓ≤3/4)
    (ht : t∈B.arcSet) (hp : 0< t) :
    0≤(2*w t-slope ℓ t*t^2*(3-t^2))*(1-B.S t)+w t*(t*B.rv t+B.S t) := by
  have hi := B.run.inside_arc ht
  have hr := aff_bound D hl hp ht.2
  unfold Forms.aff at hr
  rw [gsq B.run.lt hi] at hr
  have hd := sub_pos.mpr B.run.lt
  have hw := wpos hi
  have ht' : (1-ℓ)*t/2≤P ℓ B.S B.F t := by
    refine le_trans ?_ ((origin_ge D).trans (B.run.end_P ht))
    linarith only [mul_le_mul_of_nonneg_left ht.2 hd.le]
  have hv : 0<rwgt ℓ t := div_pos hw (npos B.run.lt hi)
  rw [P] at ht'
  rw [rv]
  linear_combination hr+w t*t*rwgt ℓ t*ht'

lemma aff_c (D : B.Radial ∨ B.Straight) (hl : ℓ≤3/4)
    (ht : t∈B.arcSet) (hp : 0< t) (hc : B.S B.z<c) (hu : c≤1) :
    0≤2*w t-slope ℓ t*t^2*(3-t^2)+w t*(t*B.rv t+B.S t)/(c-B.S t) := by
  have hr := hc.trans_le hu
  have h := room ht hr
  have h1 := (B.run.s_max ht).trans_lt hc
  have h2 := h1.trans_le hu
  have h3 : 0≤w t*(t*B.rv t+B.S t) := mul_nonneg h.hw.le
    (add_nonneg (mul_pos hp h.rv_pos).le h.hs)
  rw [← neg_le_iff_add_nonneg']
  apply le_trans _ (div_le_div_of_nonneg_left h3 (sub_pos.mpr h1) (sub_le_sub_right hu (B.S t)))
  rw [le_div_iff₀ (sub_pos.mpr h2)]
  linarith only [aff_rv D hl ht hp]

lemma cap_factor (ht : t∈B.arcSet) (he : t*T t=1)
    (ho : Ω p ℓ T t=B.U T t*(B.back T c t-B.j T t)) :
    t*w t*(T t+t*deriv T t) =
      2*w t-slope ℓ t*t^2*(3-t^2)+w t*(t*B.rv t+B.S t)/(c-B.S t)+
       (1-p)*rwgt ℓ t*t^2 := by
  have hj : B.j T t=0 := by rw [j,he,sub_self,zero_div]
  have hb : t*B.back T c t=w t/(c-B.S t) := by
    rw [back,← mul_div_assoc,mul_sub,he,w,sq]
  have ha : t*B.U T t=t*B.rv t+B.S t := by rw [U,mul_add,mul_left_comm t,he,mul_one]
  have he' : t^2*B.U T t*B.back T c t=w t*(t*B.rv t+B.S t)/(c-B.S t) := by
    rw [show t^2*B.U T t*B.back T c t=t*B.back T c t*(t*B.U T t) by ring,hb,ha,div_mul_eq_mul_div]
  rw [hj,sub_zero,Ω,show 3*t*(1-ℓ)*T t/n ℓ t=3*slope ℓ t by
    rw [show 3*t*(1-ℓ)*T t=3*(1-ℓ)*(t*T t) by ring,he,slope];ring] at ho
  have hu := u_id B.run.lt (B.run.inside_arc ht)
  rw [gsq B.run.lt (B.run.inside_arc ht)] at hu
  have hw : w t=1-t^2 := rfl
  linear_combination t^2*ho+he'+(w t+t*T t+1)*he+t^2*hu-hw

end PL01.Family.PG.Transfer.Seed.Mirror
