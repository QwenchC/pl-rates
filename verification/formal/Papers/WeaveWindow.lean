import Papers.WeaveBend
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma zero_mem (B : Seed p ℓ β L) : (0:ℝ)∈B.arcSet :=
  ⟨neg_nonpos.mpr B.run.hz.le,B.run.hz.le⟩

lemma separated (B : Seed p ℓ β L) : night B 0<day B 0 := by
  rw [night,day,rear,front,zero_div]
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero,mul_one,add_zero]
  apply div_lt_div_of_pos_left B.run.hz (by positivity)
  exact add_lt_add_right (Tile.hp_gt (zp B)) _

lemma surplus_cont (h : B.Room T c t) : ContinuousAt (surplus B c T) t := by
  have he : ContinuousAt (rwgt ℓ) t :=
    (cont_w t).div (dν ℓ t).continuousAt h.hn.ne'
  exact (h.uc.mul (h.bc.add h.jc)).sub (continuousAt_const.mul he)

def settled (B : Seed p ℓ β L) (c t : ℝ) :=
  c*(B.v-t*B.S t)^2*surplus B c (target B c) t

def Window (B : Seed p ℓ β L) (c ε : ℝ) :=
  0<ε ∧ ∀ t∈Icc (-(2*ε)) 0, night B t≤ target B c t ∧
    slack B c (night B) (target B c) t≤ settled B c t

namespace Scope
variable (H : Scope B c)
include H

lemma window : ∃ ε,Window B c ε := by
  have ht := zero_mem B
  have he := H.active ht
  have hm : night B 0< target B c 0 :=
    (separated B).trans (H.higher ⟨le_rfl,B.run.hz⟩)
  have hh : slack B c (night B) (target B c) 0< settled B c 0 := by
    have h := H.middle
    rw [crest,H.exact_law ht,mul_zero,add_zero] at h
    unfold slack
    rw [mul_zero,zero_mul,zero_mul]
    exact h
  have hS := B.cont_S ht
  have hT := he.smooth.continuousAt
  have hN := (nightfall ht).smooth.continuousAt
  have hP := surplus_cont he
  have h0 : ContinuousAt (slack B c (night B) (target B c)) 0 := by
    unfold slack
    fun_prop
  have h1 : ContinuousAt (settled B c) 0 := by
    unfold settled
    fun_prop
  have hx := (hN.eventually_lt hT hm).and (h0.eventually_lt h1 hh)
  obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp hx
  refine ⟨δ/4,by positivity,?_⟩
  intro t ht'
  have hc : dist t 0<δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonpos ht'.2]
    linarith only [ht'.1,hδ]
  exact ⟨(hp hc).1.le,(hp hc).2.le⟩
end Scope

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
