import Papers.ModeTime
import Papers.ModeSpeed
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable (B : Seed p ℓ β L)

lemma t_bound (k : ℝ) (ht : t∈B.arcSet) : (B.flow k).t t≤B.S B.z := by
  refine le_trans ?_ (B.run.s_max ht)
  change t*B.S t/B.v≤B.S t
  rw [div_le_iff₀' B.vp']
  exact mul_le_mul_of_nonneg_right (ht.2.trans B.hv) (B.run.nn _ ht).1

lemma gap {c : ℝ} (k : ℝ) (ht : t∈B.arcSet) (hs : 0<B.S t) (hc : 0<c)
    (h : c*B.z<B.v) : c*(B.flow k).t t<(B.flow k).s t := by
  simp only [flow,← mul_div_assoc,← mul_assoc]
  rw [div_lt_iff₀' B.vp']
  exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_left ht.2 hc.le).trans_lt h) hs

lemma rates (k : ℝ) (ht : t∈B.arcSet) (hs : 0<B.S t) :
    HasDerivAt (B.flow k).X ((B.flow k).w t*(B.flow k).s t-
    (B.flow k).u t*(B.flow k).X t) t ∧
    HasDerivAt (B.flow k).Y (ℓ*(B.flow k).w t*(B.flow k).t t-
    (B.flow k).u t*(B.flow k).Y t) t := by
  constructor
  · convert! (B.dK k ht hs).mul (B.dx k ht hs) using 1
    simp only [Action.Modes.X,Action.Modes.w]
    ring
  convert! (B.dK k ht hs).mul (B.dy k ht hs) using 1
  simp only [Action.Modes.Y,Action.Modes.w]
  ring

lemma at_point {c C : ℝ} (hk : 0<k) (ht : t∈B.arcSet) (hs : 0<B.S t)
    (hr : B.S B.z<1) (hc : 0<c) (hh : c≤1) (hd : c*B.z<B.v) (he : B.ceiling t≤C) :
    (B.flow k).At p ℓ c C t := by
  have h := B.run.inside_arc ht
  have hf := B.f_pos ht
  have hw := wpos h
  have hn := npos B.run.lt h
  have hv := B.vp'
  refine ⟨hc,hs,B.gap k ht hs hc hd,(B.t_bound k ht).trans_lt hr,
    (div_pos hf (mul_pos hs hn)).le,div_pos hs (mul_pos hf hw),
    div_pos (B.flux_pos hk ht) hs,?_,?_,B.dK k ht hs,B.ds k ht hs,B.dt k ht hs,
    (B.rates k ht hs).1,(B.rates k ht hs).2,?_,?_,(B.speed k ht hh he).1,
    (B.speed k ht hh he).2⟩
  · exact (B.cont_S ht).div ((B.cont_F ht).mul (cont_w t)) (mul_pos hf hw).ne'
  · exact (B.cont_F ht).div ((B.cont_S ht).mul (cont_n ℓ t)) (mul_pos hs hn).ne'
  · convert! B.dincome k ht using 1
    simp only [flow]
    field_simp
  convert! B.dbox k ht using 1
  simp only [Action.Modes.w,flow]
  field_simp
end Seed
end PL01.Family.PG.Transfer
