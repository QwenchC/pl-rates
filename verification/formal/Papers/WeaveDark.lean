import Papers.WeaveRate
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

def extra (B : Seed p ℓ β L) (T : ℝ → ℝ) (t : ℝ) :=
  (1-lever B*t)*Ω p ℓ T t+(1-ℓ)*lever B*t*rwgt ℓ t
def toll (B : Seed p ℓ β L) (T : ℝ → ℝ) (t : ℝ) :=
  (1-lever B*t)*B.U T t/(B.v-t*B.S t)

lemma rv_lower (H : Scope B c) (ht : t∈B.arcSet) :
    rwgt ℓ t*floorQ ℓ≤lever B*B.rv t := by
  rw [rv,mul_left_comm (lever B)]
  exact mul_le_mul_of_nonneg_left (H.field ht) (room ht H.hr).hr.le

lemma rw_le (B : Seed p ℓ β L) (ht : t∈B.arcSet) : rwgt ℓ t≤1 := by
  have hi := B.run.inside_arc ht
  rw [← gsq B.run.lt hi]
  nlinarith only [gp B.run.lt hi,Cutoff.gamma_le B.run.lt hi]

lemma toll_alt (H : Scope B c) (h : B.Room T c t) (ht : t≤0) :
    (1-lever B*t)*rwgt ℓ t*floorQ ℓ≤ toll B T t ∨
    rwgt ℓ t*(floorQ ℓ+lever B*T t)≤ toll B T t := by
  have hv : 0<1-lever B*t := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (lever_pos B).le ht]
  have hs := h.hs
  have hu := sub_nonneg.mpr (h.sl.le.trans H.hu)
  have hh := rv_lower H h.mem
  have he : min ((1-lever B*t)*rwgt ℓ t*floorQ ℓ) (rwgt ℓ t*(floorQ ℓ+lever B*T t))*
      (1-lever B*t*B.S t)≤(1-lever B*t)*lever B*B.U T t := by
    let l := min ((1-lever B*t)*rwgt ℓ t*floorQ ℓ) (rwgt ℓ t*(floorQ ℓ+lever B*T t))
    have h₁ : l≤(1-lever B*t)*(lever B*B.rv t) := by
      refine le_trans (min_le_left _ _) ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh hv.le
    have h₂ : l≤lever B*B.rv t+lever B*T t := by
      refine le_trans (min_le_right _ _) ?_
      rw [mul_add]
      exact add_le_add hh (mul_le_of_le_one_left (mul_nonneg (lever_pos B).le h.pos)
        (rw_le B h.mem))
    rw [U]
    linear_combination (1-B.S t)*h₁+B.S t*(1-lever B*t)*h₂
  apply min_le_iff.mp
  rw [toll,le_div_iff₀ (sub_pos.mpr h.angle)]
  apply le_of_mul_le_mul_right _ (lever_pos B)
  rw [mul_assoc _ _ (lever B),sub_mul B.v,mul_comm B.v,lv]
  linarith only [he]

namespace Normal
variable (N : Normal B T t a d)
include N

lemma dark_low (ht : t≤0) :
    rwgt ℓ t*pack t a (dark (B.z^2) ℓ (pmin ℓ) (t/B.z) a d (ratio B)-
      Tile.part (B.z^2) ℓ (t/B.z) a (ratio B))≤extra B T t := by
  have hw := wpos (B.run.inside_arc N.mem)
  have hn := npos B.run.lt (B.run.inside_arc N.mem)
  have ha := N.den
  have hz := B.run.hz
  have hv : 0<1-lever B*t := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos (lever_pos B).le ht]
  have eq : rwgt ℓ t*pack t a (dark (B.z^2) ℓ (pmin ℓ) (t/B.z) a d (ratio B)-
      Tile.part (B.z^2) ℓ (t/B.z) a (ratio B))=
      (1-lever B*t)*(Tile.omega (B.z^2) ℓ (pmin ℓ) (t/B.z) a d/(n ℓ t*a^2))+
      (1-ℓ)*lever B*t*rwgt ℓ t := by
    rw [pack,dark,ratio,show B.z*lever B*(t/B.z)=lever B*t by rw [mul_comm B.z,mul_assoc,arg],
      rewrite_t,← show w t=1-t^2 from rfl,rwgt]
    field_simp
    ring
  rw [eq,extra,N.drift]
  have hr := div_pos hw hn
  linarith only [mul_pos hv (mul_pos (show 0<rwgt ℓ t from hr) (sub_pos.mpr (floor_p B)))]
end Normal

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
