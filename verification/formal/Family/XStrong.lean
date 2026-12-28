import Family.XLine
/-! One-dimensional sharpness and the unique optimal benchmark step. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

theorem line_sharp (H : Valid p ℓ) (h : ℝ) (he : 0≤e) :
    ∃ (F : Smooth ℝ) (v : ℕ → ℝ), PL F p ∧ Strong F ℓ ∧ (∀ x, 0 ≤ F.f x) ∧
      (∃ x, F.f x=0) ∧ 0 < F.f (v 0) ∧ (∀ i, Reading F.g h e (v i) (v (i+1))) ∧
      ∀ i, F.f (v i)=((bench p h e)^2)^i * F.f (v 0) := by
  obtain ⟨s,t,hp,hs,ht,hb⟩ : ∃ s t, p ≤ s ∧ s≤1 ∧ |t-1|≤e ∧ (bench p h e)^2=(1-h*t*s)^2 := by
    rcases le_total (left p h e) (right h e) with h1|h1
    · refine ⟨1,1+e,H.hp',le_rfl,by simp [abs_of_nonneg he],?_⟩
      rw [bench,max_eq_right h1,right]
      ring
    refine ⟨p,1-e,le_rfl,H.hp',by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg he],?_⟩
    rw [bench,max_eq_left h1,left]
  have hs' := H.hp.trans_le hp
  let F := quad ℝ hs'.le hs
  let v := fun i : ℕ => (step F (h*t))^[i] 1
  refine ⟨F,v,quad_pl _ _ hp,strong_quad _ _ (H.hl'.trans hp),?_,?_,?_,?_,?_⟩
  · intro x
    change 0 ≤ s/2*‖x‖^2; positivity
  · exact ⟨0,by change s/2*‖(0:ℝ)‖^2=0;simp⟩
  · change 0 < s/2*‖(1:ℝ)‖^2
    simpa using hs'
  · intro i
    refine ⟨t • F.g (v i),?_,?_⟩
    · rw [show t • F.g (v i)-F.g (v i)=(t-1) • F.g (v i) by module,
        norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    · unfold v
      rw [smul_smul,Function.iterate_succ_apply',step]
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hv : v (i+1)=step F (h*t) (v i) := Function.iterate_succ_apply' _ _ _
    have hs'' : F.f (v (i+1))=(1-h*t*s)^2 * F.f (v i) := by
      rw [hv];exact quad_step hs'.le hs _ _
    rw [hs'',ih,← hb,pow_succ' _ i,mul_assoc]

def scStep (p e : ℝ) := 2/(1+e+p*(1-e))

theorem bench_optimal (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (hd : h≠scStep p e) :
    (bench p (scStep p e) e)^2 < (bench p h e)^2 := by
  have ht := mul_pos H.hp (sub_pos.mpr he')
  have hs : 0<1+e+p*(1-e) := by positivity
  let t := scStep p e
  have hx : t*(1+e+p*(1-e))=2 := div_mul_cancel₀ _ hs.ne'
  have hy : 1 ≤ t := by
    apply (le_div_iff₀ hs).mpr
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr he'.le) H.hp']
  have hz : left p t e=right t e := by unfold left right;linarith only [hx]
  have hu : bench p t e=right t e := by rw [bench,hz,max_self]
  have hv : 0 ≤ bench p t e := by
    rw [hu,right]
    exact add_nonneg (sub_nonneg.mpr hy) (mul_nonneg (zero_le_one.trans hy) he)
  apply pow_lt_pow_left₀ _ hv (by decide : 2≠0)
  rw [hu]
  rcases lt_or_gt_of_ne hd with hl|hr
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    rw [← hz]
    unfold left t
    linarith only [mul_lt_mul_of_pos_right hl ht]
  apply lt_of_lt_of_le _ (le_max_right _ _)
  unfold right t
  linarith only [hr,mul_le_mul_of_nonneg_right hr.le he]
end Relative
end PL01.Family
