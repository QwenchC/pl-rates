import Papers.FreeEndpoints
/-! A chord with a nonlinear clock when the two curvature parameters agree. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.RealSigns.Charts
open Interp Interp.Billiard
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {a l h T u t s v : ℝ} {D : ι → Site E} {i j : ι} {x y : E}

variable {c b q w : ℝ}

def cost (b c u : ℝ) := c*u+b^2*u^2

lemma clock_exists (hb : 0≤b) (ht : b≤T) :
    ∃ q : ℝ → ℝ, q 0=0 ∧ (0<T → q T=1) ∧
    ∀ t∈Icc 0 T, q t∈Icc (0:ℝ) 1 ∧ cost b (T^2-b^2) (q t)=t^2 := by
  have e (t) : ∃ u, (t=0 → u=0) ∧ (0<T → t=T → u=1) ∧
      (t∈Icc 0 T → u∈Icc (0:ℝ) 1 ∧ cost b (T^2-b^2) u=t^2) := by
    by_cases h : t=0
    · exact ⟨0,fun _ => rfl,fun ht he => (ht.ne (h.symm.trans he)).elim,
        fun _ => ⟨left_mem_Icc.mpr zero_le_one,by simp [h,cost]⟩⟩
    by_cases g : t=T
    · exact ⟨1,fun he => (h he).elim,fun _ _ => rfl,
        fun _ => ⟨right_mem_Icc.mpr zero_le_one,by rw [cost,g];ring⟩⟩
    by_cases h1 : t∈Icc 0 T
    · have hc : Continuous (cost b (T^2-b^2)) := by unfold cost;fun_prop
      have hf : t^2∈Icc (cost b (T^2-b^2) 0) (cost b (T^2-b^2) 1) := by
        simp only [cost,zero_pow (by decide : 2≠0),mul_zero,add_zero,one_pow,mul_one,sub_add_cancel]
        exact ⟨sq_nonneg _,(sq_le_sq₀ h1.1 (hb.trans ht)).mpr h1.2⟩
      obtain ⟨w,hw,he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hf
      exact ⟨w,fun e => (h e).elim,fun _ e => (g e).elim,fun _ => ⟨hw,he⟩⟩
    exact ⟨0,fun _ => rfl,fun _ e => (g e).elim,fun e => (h1 e).elim⟩
  choose q hq h1 he using e
  exact ⟨q,hq 0 rfl,fun u => h1 _ u rfl,he⟩

lemma clock_side (hc : 0≤c) (hq : 0≤q) (he : cost b c q=t^2) :
    2*b*t≤c+2*b^2*q := by
  apply le_of_sq_le_sq _ (by positivity)
  unfold cost at he
  nlinarith only [congrArg (fun x : ℝ => 4*b^2*x) he,sq_nonneg c]

lemma clock_travel (hc : 0≤c) (ht : 0≤t) (hs : 0 ≤ s) (hq : 0≤q) (hw : 0≤w)
    (h1 : cost b c q=t^2) (h2 : cost b c w=s^2) : |q-w| *b ≤ |t-s| := by
  by_cases he : t+s=0
  · have ht0 : t=0 := by linarith
    have hs0 : s=0 := by linarith
    rw [ht0,hs0,sub_self,abs_zero]
    have hb (w : ℝ) (hw : 0≤w) (e : cost b c w=0) : b*w=0 := by
      rw [cost] at e
      nlinarith [mul_nonneg hc hw,sq_nonneg (b*w)]
    have h3 := hb q hq (by simpa only [ht0,zero_pow (by decide : 2≠0)] using h1)
    have h4 := hb w hw (by simpa only [hs0,zero_pow (by decide : 2≠0)] using h2)
    rw [abs_eq_max_neg];by_cases h : b=0
    · simp [h]
    rw [(mul_eq_zero.mp h3).resolve_left h,(mul_eq_zero.mp h4).resolve_left h];simp
  have he' : 0<t+s := lt_of_le_of_ne (add_nonneg ht hs) (Ne.symm he)
  have ha := clock_side hc hq h1;have hb := clock_side hc hw h2
  have hu : (q-w)*(c+b^2*(q+w))=(t-s)*(t+s) := by
    unfold cost at h1 h2;linarith
  have hv := congrArg abs hu
  rw [abs_mul,abs_mul,abs_of_pos he',abs_of_nonneg (by positivity : 0≤c+b^2*(q+w))] at hv
  apply le_of_mul_le_mul_right _ he'
  rw [← hv,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

end PL01.Family.RealSigns.Charts
