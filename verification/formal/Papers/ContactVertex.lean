import Papers.ContactSimilar
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)
open Fan (Motion)
variable (hk : 0<k) (he : (1-p)*k^2=p-ℓ)
open Fan.Motion

def vertex (k : ℝ) : R2 := !₂[-x0 L,B.y0/k]

lemma vertex_eq (k : ℝ) :
    mirror L⁻¹ (start L⁻¹ (B.v/k))=B.vertex k := by
  have hp := B.lp
  have hn := sub_pos.mpr B.hl
  have hh : 0<1-L⁻¹ := sub_pos.mpr ((inv_lt_one₀ hp).mpr B.hl)
  ext i
  fin_cases i
  · simp [mirror,start,vertex,x0]
    field_simp
    ring
  simp [mirror,start,vertex,y0]
  field_simp


def margin (t : ℝ) := B.y0+(B.path t).a*x0 L-(B.path t).proj

lemma pen_der (ht : 0<t) :
    HasDerivAt ((B.motion hk he).pen (B.vertex k)) ((1-p)*B.margin t) t := by
  have hR := (B.motion hk he).dr t ht.ne'
  have hC := (B.similar hk he).db _ ht.ne'
  rw [B.at_proj] at hC
  have hy := ((hasDerivAt_id' t).const_mul ((1-p)*k)).mul_const (B.vertex k 1)
  convert! ((hR.mul_const (B.vertex k 0)).add hy).sub hC using 1
  simp [margin,vertex]
  rw [show (B.motion hk he).angle t=(B.path t).a from rfl]
  field_simp
  ring

lemma dominates (ht : 0≤t) :
    (B.motion hk he).pen (B.vertex k) t≤(B.motion hk he).pen (B.vertex k) B.A := by
  have h := (B.motion hk he).pen_cont (B.similar hk he).cont (B.vertex k)
  have hp := sub_nonneg.mpr B.run.hu.le
  rcases le_total t B.A with a|a
  · apply increase a h.continuousOn
    intro u hu
    have h1 := ht.trans_lt hu.1
    exact ⟨_,B.pen_der hk he h1,mul_nonneg hp (sub_nonneg.mpr (B.left_slope ⟨h1,hu.2⟩))⟩
  apply neg_le_neg_iff.mp
  apply increase (u:=fun t => -(B.motion hk he).pen (B.vertex k) t) a h.neg.continuousOn
  intro u hu
  exact ⟨_,(B.pen_der hk he (B.ap.trans hu.1)).neg,
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr (B.right_slope hu.1)))⟩
end Seed
end PL01.Family.PG.Transfer
