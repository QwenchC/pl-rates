import Papers.ZephyrPoint
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}

def agrees (f : ℝ → ℝ) (x : ℝ) :=
  (0<f x ↔ 0<deriv gain (ratio x)) ∧ (f x<0 ↔ deriv gain (ratio x)<0)

lemma signed {L : ℝ → Chart} {f g : ℝ → ℝ} {a b : ℝ}
    (H : Panel (ratio a) (ratio b) (L ∘ coordinate) (g ∘ coordinate))
    (hf : ∀ u,f u=gauge (L u) (baseline u)) (ha : 0≤a) (hx : 0<x) (hc : x∈Icc a b) :
    agrees f x := by
  have hp : ratio x∈Ioo (0:ℝ) 1 := ⟨ratio_pos hx,ratio_lt _⟩
  have hi : ratio x∈partI (ratio a) (ratio b) :=
    ⟨⟨ratio_le ha hc.1,ratio_le hx.le hc.2⟩,hp⟩
  have hh := H.root _ hi
  have he := transfer hh hp (H.coord _ hi) (H.matchQ _ hi)
    ((H.matchG _ hi).trans (H.read _ hi).symm)
  have hv := factor_pos hh (Profile.pos (Ioo_subset_Ico_self hp))
  rw [Function.comp_apply,coord_ratio hx.le] at he hv
  unfold agrees
  rw [hf,baseline,he]
  exact ⟨mul_pos_iff_of_pos_left hv,⟨fun hh => neg_of_mul_neg_right hh hv.le,fun hh => mul_neg_of_pos_of_neg hv hh⟩⟩

lemma Delta.sign (h : x∈Ioc (0:ℝ) Slate.Delta.mark) : agrees Delta.price x := by
  have he := Slate.Delta.panel
  rw [show (0:ℝ)=ratio 0 by norm_num [ratio]] at he
  exact signed he Delta.price_eq le_rfl h.1 (Ioc_subset_Icc_self h)
lemma Gamma.sign (h : x∈Icc Slate.Delta.mark Slate.Gamma.mark) : agrees Gamma.price x :=
  signed Slate.Gamma.panel Gamma.price_eq ordered.1.le (ordered.1.trans_le h.1) h
lemma Beta.sign (h : x∈Icc Slate.Gamma.mark Slate.Beta.mark) : agrees Beta.price x :=
  signed Slate.Beta.panel Beta.price_eq (ordered.1.trans ordered.2.1).le
    ((ordered.1.trans ordered.2.1).trans_le h.1) h
lemma Alpha.sign (h : x∈Icc Slate.Beta.mark 1) : agrees Alpha.price x := by
  have he := Slate.Alpha.panel
  rw [show (1:ℝ)/2=ratio 1 by norm_num [ratio]] at he
  have hb := (ordered.1.trans ordered.2.1).trans ordered.2.2.1
  exact signed he Alpha.price_eq hb.le (hb.trans_le h.1) h

end PL01.Family.TwoQuery.Slate.Profit
