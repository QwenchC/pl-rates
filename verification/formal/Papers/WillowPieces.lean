import Papers.WillowCheck0
import Papers.WillowCheck1
import Papers.WillowCheck2
import Papers.WillowCheck3
import Papers.WillowCheck4
import Papers.WillowCheck5
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

def gradient (x : ℝ) := -deriv objective (ratio x)
lemma ratio_smooth (x : ℝ) : AnalyticAt ℝ ratio x := by
  have h : AnalyticAt ℝ (fun y => y^2) x := analyticAt_id.pow 2
  apply h.div (analyticAt_const.add h)
  change 1+x^2≠0
  positivity

lemma ratio_le {a b : ℝ} (ha : 0≤a) (h : a≤b) : ratio a≤ratio b :=
  h.eq_or_lt.elim (fun h => (congrArg ratio h).le) fun h => (ratio_mono ha h).le

lemma grad_read {a b : ℝ} {L : ℝ → Chart} {G : ℝ → ℝ}
    (H : Panel (ratio a) (ratio b) (L ∘ coordinate) (G ∘ coordinate))
    (ha : 0≤a) (hx : 0<x) (hi : x∈Icc a b) : gradient x=G x := by
  have hh := ratio_le ha hi.1
  have hu : ratio x∈Ioo (0:ℝ) 1 := ⟨ratio_pos hx,ratio_lt x⟩
  have he := H.matchG (ratio x) ⟨⟨hh,ratio_le hx.le hi.2⟩,hu⟩
  rw [gradient,slope_eq hu,neg_neg,he,Function.comp_apply,coord_ratio hx.le]

lemma gradient_D (hx : x∈Ioc (0:ℝ) Delta.mark) : gradient x=Delta.readrate x := by
  have h := Delta.panel
  rw [show (0:ℝ)=ratio 0 by norm_num [ratio]] at h
  exact grad_read h le_rfl hx.1 (Ioc_subset_Icc_self hx)
lemma gradient_G (hx : x∈Icc Delta.mark Gamma.mark) : gradient x=Gamma.readrate x :=
  grad_read Gamma.panel ordered.1.le (ordered.1.trans_le hx.1) hx
lemma gradient_B (hx : x∈Icc Gamma.mark Beta.mark) : gradient x=Beta.readrate x :=
  grad_read Beta.panel (ordered.1.trans ordered.2.1).le
    ((ordered.1.trans ordered.2.1).trans_le hx.1) hx
lemma gradient_A (hx : x∈Icc Beta.mark 1) : gradient x=Alpha.readrate x := by
  have h := Alpha.panel
  rw [show (1:ℝ)/2=ratio 1 by norm_num [ratio]] at h
  have hp := (ordered.1.trans ordered.2.1).trans ordered.2.2.1
  exact grad_read h hp.le (hp.trans_le hx.1) hx

lemma deriv_agree {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a<b) (he : EqOn f g (Icc a b)) (hx : x∈Icc a b)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv f x=deriv g x := by
  have h₁ : HasDerivWithinAt f (deriv g x) (Icc a b) x :=
    hg.hasDerivAt.hasDerivWithinAt.congr he (he hx)
  have h₂ := uniqueDiffOn_Icc hab x hx
  exact (hf.hasDerivAt.hasDerivWithinAt.derivWithin h₂).symm.trans (h₁.derivWithin h₂)

end PL01.Family.TwoQuery.Slate
