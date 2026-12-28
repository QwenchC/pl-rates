import Papers.WeaveDark
import Papers.WeaveClear
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile
namespace Normal
variable (N : Normal B T t a d)
include N

lemma oweA (ht : t≤0) :
    rwgt ℓ t*pack t a (darkA (B.z^2) ℓ (pmin ℓ) (t/B.z) a d (ratio B)-
      Tile.part (B.z^2) ℓ (t/B.z) a (ratio B))≤
      extra B T t+(1-lever B*t)*rwgt ℓ t*floorQ ℓ*(1-t*T t) := by
  have hw := wpos (B.run.inside_arc N.mem)
  have ha := N.den
  have hz := B.run.hz
  refine le_trans ?_ (add_le_add (N.dark_low ht) (le_refl _))
  apply le_of_eq
  rw [darkA,pack,pack,rewrite_t,← show w t=1-t^2 from rfl,N.angle]
  generalize dark (B.z^2) ℓ (pmin ℓ) (t/B.z) a d (ratio B)=x
  generalize Tile.part (B.z^2) ℓ (t/B.z) a (ratio B)=y
  unfold floorQ ratio
  field_simp
  ring

lemma oweB (ht : t≤0) :
    rwgt ℓ t*pack t a (darkB (B.z^2) ℓ (pmin ℓ) (t/B.z) a d (ratio B)-
      Tile.part (B.z^2) ℓ (t/B.z) a (ratio B))≤
      extra B T t+rwgt ℓ t*(floorQ ℓ+lever B*T t)*(1-t*T t) := by
  have hw := wpos (B.run.inside_arc N.mem)
  have ha := N.den
  have hz := B.run.hz
  refine le_trans ?_ (add_le_add (N.dark_low ht) (le_refl _))
  apply le_of_eq
  rw [darkB,pack,pack,rewrite_t,← show w t=1-t^2 from rfl,N.angle,N.eq]
  generalize dark (B.z^2) ℓ (pmin ℓ) (t/B.z) a d (ratio B)=x
  generalize Tile.part (B.z^2) ℓ (t/B.z) a (ratio B)=y
  unfold floorQ ratio
  field_simp
  ring

lemma bill (H : Scope B c) (ht : t≤0)
    (h₁ : Row (B.z^2) ℓ (t/B.z) a (darkA (B.z^2) ℓ (pmin ℓ) (t/B.z) a d))
    (h₂ : Row (B.z^2) ℓ (t/B.z) a (darkB (B.z^2) ℓ (pmin ℓ) (t/B.z) a d)) :
    (1-ℓ)*rwgt ℓ t≤B.U T t*link B T t+B.S t*(extra B T t+toll B T t*(1-t*T t)) := by
  rcases toll_alt H (N.within H) ht with he|he
  · exact N.combine H h₁ ((N.oweA ht).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr N.cap.le))))
  exact N.combine H h₂ ((N.oweB ht).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr N.cap.le))))
end Normal

namespace Scope
variable (H : Scope B c)
include H

lemma night_drift (ht : t∈B.arcSet) (hn : t≤0) : 0<Ω p ℓ (night B) t :=
  (nightfall ht).flow (H.shade ht hn).omega

lemma night_excess (ht : t∈B.arcSet) (hn : t≤0) : 0<excess B c (night B) t := by
  have e := (nightfall ht).back H (r:=5)
    (Or.inl ⟨div_nonpos_of_nonpos_of_nonneg hn B.run.hz.le,rfl⟩)
    (by rw [show (5:ℝ)/5=1 by norm_num];exact (H.shade ht hn).disc)
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ((nightfall ht).within H).hu.le
    (sub_nonpos.mpr e)).trans_lt (H.night_drift ht hn))

lemma night_crest (ht : t∈B.arcSet) (hn : t≤0) : 0≤crest B c (night B) t := by
  have n := nightfall ht
  have h := n.within H
  have s := H.shade ht hn
  rw [crest_eq h]
  have he := n.bill H hn (shadeRowA s) (shadeRowB s)
  unfold link extra toll at he
  rw [show (1-ℓ)*lever B*t*rwgt ℓ t=(1-ℓ)*rwgt ℓ t*lever B*t by ring] at he
  exact restore_num h.hs H.cp H.hu B.vp' (sub_pos.mpr h.angle)
    (sub_nonneg.mpr n.high.le) (sub_nonneg.mpr n.cap.le) (H.night_drift ht hn).le h.hu.le
    (lv B) he
end Scope
end PL01.Family.PG.Transfer.Seed.Mirror.Weave
