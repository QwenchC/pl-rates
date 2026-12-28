import Papers.ContactClock
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)

def tile (t : ℝ) : Node :=
  if t≤B.M then B.arc (B.angle t) else B.bar (t-B.M)

lemma tile_arc (h : t≤B.M) : B.tile t=B.arc (B.angle t) := ite_eq_left h

lemma tile_bar (h : B.M≤t) : B.tile t=B.bar (t-B.M) := by
  rcases h.eq_or_lt with e|e
  · rw [← e,sub_self,B.zero,B.tile_arc le_rfl]
    exact congrArg B.arc (B.undo (right_mem_Icc.mpr B.zle))
  exact ite_eq_right e.not_ge

lemma tile_first : B.tile B.A=B.arc (-B.z) := by
  rw [B.tile_arc B.ordered.le]
  exact congrArg B.arc (B.undo (left_mem_Icc.mpr B.zle))

lemma tile_last : B.tile (L*B.A)=(B.tile B.A).scale L (-1) := by
  rw [B.tile_bar B.space,B.tile_first,← B.endpoints,add_sub_cancel_left,B.last]

lemma tile_time (h : t∈Icc B.A (L*B.A)) : (B.tile t).time p ℓ=t := by
  rcases le_total t B.M with e|e
  · rw [B.tile_arc e]
    exact (B.read_angle ⟨h.1,e⟩).2
  rw [B.tile_bar e,B.bar_time,add_sub_cancel]

lemma tile_small (h : t∈Icc B.A (L*B.A)) : |(B.tile t).a|≤ B.z := by
  rcases le_total t B.M with e|e
  · rw [B.tile_arc e]
    exact abs_le.mpr (B.read_angle ⟨h.1,e⟩).1
  rw [B.tile_bar e]
  exact (abs_of_pos B.run.hz).le

lemma tile_proj (h : t∈Icc B.A (L*B.A)) :
    B.y0+(B.tile t).a*x0 L≤(B.tile t).proj ∧
    (B.tile t).proj≤L*(B.y0-(B.tile t).a*x0 L) := by
  rcases le_total t B.M with e|e
  · rw [B.tile_arc e]
    have h1 := (B.read_angle ⟨h.1,e⟩).1.2
    simp only [arc,Node.proj]
    constructor
    · exact le_of_eq (by ring)
    linarith only [B.cone,mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by linarith [B.lp] : 0≤1+L) B.xp.le)]
  rw [B.tile_bar e]
  have ht : t-B.M≤B.h := by linarith [h.2,B.endpoints]
  have h1 : 0<1-B.z^2 := wpos B.run.right
  have h2 : (1-B.z^2)*B.h=B.v-B.z := by
    linear_combination B.stopY-B.z*B.stopX
  simp only [bar,Node.proj]
  constructor
  · linarith only [mul_nonneg h1.le (sub_nonneg.mpr e)]
  linarith only [mul_le_mul_of_nonneg_left ht h1.le,h2,B.yeq,
    congrArg (B.z*·) B.xeq]
end Seed
end PL01.Family.PG.Transfer
