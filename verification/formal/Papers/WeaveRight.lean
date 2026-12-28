import Papers.WeaveReach
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

def surplus (B : Seed p ℓ β L) (c : ℝ) (T : ℝ → ℝ) (t : ℝ) :=
  B.U T t*(B.back T c t+B.j T t)-(1-ℓ)*rwgt ℓ t
def excess (B : Seed p ℓ β L) (c : ℝ) (T : ℝ → ℝ) (t : ℝ) :=
  Ω p ℓ T t-B.U T t*(B.back T c t-B.j T t)
def crest (B : Seed p ℓ β L) (c : ℝ) (T : ℝ → ℝ) (t : ℝ) :=
  c*(B.v-t*B.S t)^2*surplus B c T t+
    B.S t*(B.v-c*t)*(B.v-t*B.S t)*excess B c T t

lemma sum_diff (hs : B.S t<c) (hv : t*B.S t<B.v) :
    (c-B.S t)*(B.v-t*B.S t)*(B.back T c t+B.j T t-(B.back X c t+B.j X t))=
      (B.v-c*t)*(T t-X t) := by
  have := sub_pos.mpr hs
  have := sub_pos.mpr hv
  have := sub_pos.mpr (show B.S t*t<B.v by rw [mul_comm];exact hv)
  unfold Seed.back j
  field_simp
  ring

lemma up_total (h : B.Room X c t) (hv : c*t<B.v) (he : X t<T t) :
    B.U X t*(B.back X c t+B.j X t)<B.U T t*(B.back T c t+B.j T t) := by
  have h1 : B.back X c t+B.j X t<B.back T c t+B.j T t := by
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ (mul_pos (sub_pos.mpr h.sl) (sub_pos.mpr h.angle)).le
    rw [sum_diff h.sl h.angle]
    exact mul_pos (sub_pos.mpr hv) (sub_pos.mpr he)
  have hu : B.U X t≤B.U T t := add_le_add le_rfl (mul_le_mul_of_nonneg_left he.le h.hs)
  have hs : 0≤B.back X c t+B.j X t :=
    add_nonneg (div_nonneg (sub_nonneg.mpr h.high) (sub_nonneg.mpr h.sl.le)) h.j_pos
  exact (mul_lt_mul_of_pos_left h1 h.hu).trans_le (mul_le_mul_of_nonneg_right hu (hs.trans h1.le))

namespace Scope
variable (H : Scope B c)
include H

lemma edge (ht : t∈Ico 0 B.z) : 0< surplus B c (target B c) t := by
  have e : t∈B.arcSet := ⟨(neg_nonpos.mpr B.run.hz.le).trans ht.1,ht.2.le⟩
  have hv : c*t<B.v :=
    (mul_le_of_le_one_left ht.1 H.hu).trans_lt (ht.2.trans_le B.hv)
  exact sub_pos.mpr ((H.clear e ht.1).trans_lt
    (up_total ((daytime e ht.1).within H) hv (H.higher ht)))

lemma right (ht : t∈B.arcSet) (h : 0≤ t) : 0≤ surplus B c (target B c) t := by
  rcases ht.2.eq_or_lt with e|e
  · have hu := H.clear ht h
    have he : target B c t=day B t := by
      rw [e,H.term,mark,day,div_self B.run.hz.ne',front]
      ring
    unfold surplus
    rw [U,Seed.back,j,he]
    exact sub_nonneg.mpr hu
  exact (H.edge ⟨h,e⟩).le

lemma exact_law (ht : t∈B.arcSet) : excess B c (target B c) t=0 :=
  sub_eq_zero.mpr (H.law ht)

lemma right_crest (ht : t∈B.arcSet) (h : 0≤ t) : 0≤crest B c (target B c) t := by
  rw [crest,H.exact_law ht,mul_zero,add_zero]
  exact mul_nonneg (mul_nonneg H.cp.le (sq_nonneg _)) (H.right ht h)

lemma middle : 0<crest B c (target B c) 0 := by
  have he : (0:ℝ)∈B.arcSet := ⟨neg_nonpos.mpr B.run.hz.le,B.run.hz.le⟩
  rw [crest,H.exact_law he,mul_zero,add_zero]
  exact mul_pos (mul_pos H.cp (sq_pos_of_pos (sub_pos.mpr (H.active he).angle)))
    (H.edge ⟨le_rfl,B.run.hz⟩)
end Scope

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
