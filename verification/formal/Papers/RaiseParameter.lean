import Family.Change
import Papers.GaussLimit
/-! Perturb the PL parameter on either branch, including the junction. -/
open Set Real Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace PL01.Family.Raise
open Remote
variable (κ : Param) {v z h d c : ℝ}

lemma a_cont : ContinuousAt (fun t => (shifted κ t).a) 0 := by
  simp only [shifted]
  fun_prop

lemma angle_cont (v : ℝ) : ContinuousAt (fun t => angle (shifted κ t) 0 v) 0 := by
  have h : ContinuousAt (fun t => (shifted κ t).K) 0 := (b_cont κ).continuousAt.sqrt
  have h0 := (shifted κ 0).Kpos.ne'
  unfold angle
  fun_prop

lemma ratio_cont (z : ℝ) {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    ContinuousAt (fun t => ratio (shifted κ t) z (g t)) 0 := by
  have hb := (b_cont κ).continuousAt (x:=0)
  exact (hb.add continuousAt_const).sqrt.div (hb.add (hg.pow 2)).sqrt (radius_pos _ _).ne'

lemma short_cont (hv : 0 < v) (hl : v ≤ root κ 0) :
    ContinuousAt (fun t => lowD (shifted κ t) v) 0 ∧
    ContinuousAt (fun t => lowR (shifted κ t) v) 0 := by
  have ht := angle_cont κ v
  have ha := a_cont κ
  have ha0 := (shifted κ 0).ha
  have hr := ratio_cont κ 0 (continuousAt_const (y:=v))
  have hk : ContinuousAt (fun t => lowK (shifted κ t) v) 0 := by
    simp_rw [lowK_eq _ hv]
    exact (hr.mul continuousAt_const).div (continuous_sin.continuousAt.comp ht)
      (by simpa using (low_sin κ hv hl).ne')
  by_cases hm : κ.m=0
  · have h (t : ℝ) : (shifted κ t).m=0 := hm
    simp only [lowD,lowR,lowP,h,ite_true]
    constructor <;> fun_prop (disch:=positivity)
  have h (t : ℝ) : (shifted κ t).m ≠ 0 := hm
  simp only [lowD,lowR,lowP,ite_eq_right (h _)]
  change ContinuousAt (fun t => (lowK (shifted κ t) v-1)/κ.m) 0 ∧
    ContinuousAt (fun t => (ratio (shifted κ t) 0 v + (shifted κ t).a *
      ((ratio (shifted κ t) 0 v - lowK (shifted κ t) v * cos (angle (shifted κ t) 0 v))/κ.m))/
      (1+(shifted κ t).a)) 0
  constructor <;> fun_prop (disch:=positivity)

lemma crit_cont (hz : 0 ≤ z) : ContinuousAt (fun t => critical (shifted κ t) z) 0 := by
  have hv := root_cont_shift κ hz
  have hr : ContinuousAt (fun t => rho (shifted κ t) z) 0 := ratio_cont κ z hv
  by_cases hm : κ.m=0
  · have h (t : ℝ) : (shifted κ t).m=0 := hm
    have ha := a_cont κ
    have ha0 := (shifted κ 0).ha
    simp only [critical,h,ite_true,convexD]
    fun_prop (disch:=positivity)
  have h (t : ℝ) : (shifted κ t).m ≠ 0 := hm
  simp only [critical,ite_eq_right (h _),critK,tau,target]
  change ContinuousAt (fun t => (κ.n*rho (shifted κ t) z*
    M ((Family.root (shifted κ t) z+κ.m*z)/κ.n)/M z-1)/κ.m) 0
  unfold M
  fun_prop

end PL01.Family.Raise
