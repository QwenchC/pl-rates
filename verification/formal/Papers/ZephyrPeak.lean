import Papers.ZephyrDerivatives
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

def peak := ratio Beta.opt
lemma peak_pos : 0<Beta.opt := (ordered.1.trans ordered.2.1).trans Beta.range.1
lemma peak_zone : peak∈Ioo p₂ p₁ :=
  ⟨ratio_mono (ordered.1.trans ordered.2.1).le Beta.range.1,ratio_mono peak_pos.le Beta.range.2⟩
lemma peak_range : peak∈Ioo (0:ℝ) (1/2) :=
  ⟨ratio_pos peak_pos,peak_zone.2.trans (pOrder.2.2.2.1.trans pOrder.2.2.2.2)⟩
lemma peak_inner : peak∈Ioo (0:ℝ) 1 := ⟨peak_range.1,ratio_lt _⟩

lemma beta_left (hx : x∈Icc Slate.Gamma.mark Slate.Beta.mark) (h : x<Beta.opt) :
    0<deriv gain (ratio x) := by
  have hh := Beta.change.left _ (Slate.Beta.domain hx) h
  simp only [Pi.neg_apply,neg_lt_zero] at hh
  exact (Beta.sign hx).1.mp hh
lemma beta_right (hx : x∈Icc Slate.Gamma.mark Slate.Beta.mark) (h : Beta.opt<x) :
    deriv gain (ratio x)<0 := by
  have hh := Beta.change.right _ (Slate.Beta.domain hx) h
  rw [Pi.neg_apply,neg_pos] at hh
  exact (Beta.sign hx).2.mp hh
lemma gamma_left (hx : x∈Icc Slate.Delta.mark Slate.Gamma.mark) :
    0<deriv gain (ratio x) := by
  have hl := beta_left (left_mem_Icc.mpr ordered.2.2.1.le) Beta.range.1
  have hh := (Gamma.sign (right_mem_Icc.mpr ordered.2.1.le)).1.mpr hl
  have hd := Slate.Gamma.domain (right_mem_Icc.mpr ordered.2.1.le)
  exact (Gamma.sign hx).1.mp
    (earlier Gamma.one_way (Slate.Gamma.domain hx) hd hx.2 hh)

lemma increasing {p : ℝ} (h : p∈Ioo (0:ℝ) peak) : 0<deriv gain p := by
  have hp : p∈Ioo (0:ℝ) 1 := ⟨h.1,h.2.trans peak_inner.2⟩
  have he := (coordinate_strict hp peak_inner h.2).trans_eq (coord_ratio peak_pos.le)
  have ht := coordinate_pos hp.1 hp.2
  rw [← inverse hp.1.le hp.2]
  rcases le_or_gt (coordinate p) Slate.Delta.mark with h'|h'
  · exact (Delta.sign ⟨ht,h'⟩).1.mp (Delta.pos ⟨ht,h'⟩)
  rcases le_or_gt (coordinate p) Slate.Gamma.mark with h''|h''
  · exact gamma_left ⟨h'.le,h''⟩
  exact beta_left ⟨h''.le,(he.trans Beta.range.2).le⟩ he
lemma decreasing {p : ℝ} (h : p∈Ioc peak (1/2)) : deriv gain p<0 := by
  have hp : p∈Ioo (0:ℝ) 1 := ⟨peak_inner.1.trans h.1,by linarith [h.2]⟩
  have he := (coord_ratio peak_pos.le).symm.trans_lt (coordinate_strict peak_inner hp h.1)
  rw [← inverse hp.1.le hp.2]
  rcases le_or_gt (coordinate p) Slate.Beta.mark with h'|h'
  · exact beta_right ⟨(Beta.range.1.trans he).le,h'⟩ he
  have hc := half_coord hp.1 h.2
  exact (Alpha.sign ⟨h'.le,hc.2⟩).2.mp (Alpha.neg ⟨h'.le,hc.2⟩)

end PL01.Family.TwoQuery.Slate.Profit
