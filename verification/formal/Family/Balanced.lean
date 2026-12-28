import Family.FlatFace
/-! The boundary class has a balanced two-eigenvalue quadratic witness. -/
open Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace PL01.Family
variable {p ℓ H Q : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def ExactLine (F : Smooth E) (x y : E) : Prop :=
  ∃ h : ℝ, y=step F h x ∧ ∀ t : ℝ, F.f y ≤ F.f (step F t x)

def LineSharp (p ℓ H Q : ℝ) : Prop :=
  ∃ (F : Smooth Plane) (x : ℕ → Plane), Admissible F p ℓ ∧ 0 < F.f (x 0) ∧
    ∀ i : ℕ, x (i+1)=step F H (x i) ∧ F.f (x (i+1))=Q*F.f (x i) ∧
      ∀ t : ℝ, F.f (step F t (x i)) ≤ F.f (x (i+1)) → step F t (x i) = x (i+1)

namespace Balanced
def solution (hp : 0 < p) (hp' : p ≤ 1) : Smooth Plane where
  f x := p/2*‖x‖^2+(1-p)/2*⟪axes.e,x⟫^2
  g x := p • x+((1-p)*⟪axes.e,x⟫) • axes.e
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have he := (innerSL ℝ axes.e).hasFDerivAt (x:=x)
    convert (((hasFDerivAt_id (𝕜:=ℝ) x).norm_sq.const_mul (p/2)).add
      ((he.pow 2).const_mul ((1-p)/2))) using 1
    all_goals try rfl
    ext v
    simp
    ring
  lip x y := by
    rw [show p • x+((1-p)*⟪axes.e,x⟫) • axes.e-(p • y+((1-p)*⟪axes.e,y⟫) • axes.e)=
      p • (x-y)+((1-p)*⟪axes.e,x-y⟫) • axes.e by rw [inner_sub_right];module]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm axes.e (x-y),
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,axes.en,mul_one,sq_abs]
    have h := abs_real_inner_le_norm axes.e (x-y)
    rw [axes.en,one_mul] at h
    have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h1
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp') (add_nonneg zero_le_one hp.le))
      (sub_nonneg.mpr h1)]

variable (hp : 0 < p) (hp' : p ≤ 1)
lemma lower (hl : ℓ ≤ p) : Strong (solution hp hp') ℓ := by
  intro x y
  simp only [solution,inner_add_left,real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq]
  have h := mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg ‖y-x‖)
  rw [norm_sub_sq_real, real_inner_comm x y] at h ⊢
  linarith only [h,mul_nonneg (sub_nonneg.mpr hp') (sq_nonneg (⟪axes.e,y⟫-⟪axes.e,x⟫))]

lemma adm (hl : ℓ ≤ p) : Admissible (solution hp hp') p ℓ := by
  have he : (solution hp hp').f 0=0 := by simp [solution]
  refine ⟨(lower hp hp' le_rfl).pl hp he,lower hp hp' hl,?_,0,he⟩
  intro x
  simp only [solution]
  have hh := sub_nonneg.mpr hp'
  positivity

def pt (t s : ℝ) := t • axes.e+s • axes.u
lemma proj (t s : ℝ) : ⟪axes.e,pt t s⟫=t := by
  simp only [pt,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,axes.en,axes.eu]
  ring
lemma value (t s : ℝ) : (solution hp hp').f (pt t s)=(t^2+p*s^2)/2 := by
  simp only [solution,proj]
  rw [pt,axes_sq axes.en axes.un axes.eu]
  ring
lemma grad (t s : ℝ) : (solution hp hp').g (pt t s)=pt t (p*s) := by
  simp only [solution,proj]
  unfold pt
  module

def b (p : ℝ) := 2/(1+p)-1
def X (p : ℝ) (i : ℕ) := pt ((-b p)^i*p) (b p^i)

lemma next (i : ℕ) : X p (i+1) = step (solution hp hp') (2/(1+p)) (X p i) := by
  have he : 1-p*(2/(1+p))=b p := by unfold b;field_simp; ring
  rw [X,X,step,grad,pow_succ,pow_succ]
  unfold pt
  rw [show -(b p)=1-2/(1+p) by unfold b;ring]
  match_scalars
  · ring
  · linear_combination -(b p^i)*he
lemma value_X (i : ℕ) : (solution hp hp').f (X p i)=(b p^2)^i*((p^2+p)/2) := by
  rw [X,value,mul_pow,← pow_mul,← pow_mul,← pow_mul, Nat.mul_comm i 2,pow_mul,neg_sq]
  ring
lemma value_pos : 0 < (solution hp hp').f (X p 0) := by
  rw [value_X]
  positivity
lemma ortho (i : ℕ) : ⟪(solution hp hp').g (X p (i+1)),(solution hp hp').g (X p i)⟫=0 := by
  rw [X,X,grad,grad,pt,pt,axes_inner axes.en axes.un axes.eu,pow_succ,pow_succ]
  have he : ((-b p)^i)^2=(b p^i)^2 := by
    rw [← pow_mul,← pow_mul,Nat.mul_comm i 2,pow_mul,neg_sq,pow_mul]
  linear_combination -b p*p^2*he

lemma support (i : ℕ) (t : ℝ) :
    (solution hp hp').f (X p (i+1))+p/2*‖(2/(1+p)-t) • (solution hp hp').g (X p i)‖^2 ≤
      (solution hp hp').f (step (solution hp hp') t (X p i)) := by
  have h := lower hp hp' le_rfl (X p (i+1)) (step (solution hp hp') t (X p i))
  have eq : step (solution hp hp') t (X p i)-X p (i+1)=(2/(1+p)-t) • (solution hp hp').g (X p i) := by
    rw [next hp hp',step,step]
    module
  rwa [eq,real_inner_smul_right,ortho,mul_zero,add_zero] at h

lemma endpoint (H : Valid p ℓ) (hn : ¬Interior p ℓ) :
    bestStep p ℓ=2/(1+p) ∧ optimum p ℓ=b p^2 := by
  have hp := H.hp
  have hh : 0 < bestStep p ℓ := zero_lt_one.trans_le (bestStep_mem H).1
  have he : 1-p*(2/(1+p))=b p := by unfold b;field_simp;ring
  rw [optimum,rate,ite_eq_right hh.not_ge,dite_eq_right hn,bestStep,dite_eq_right hn,scRate,he]
  exact ⟨rfl,congrArg (fun w : ℝ => w^2) (max_self _)⟩

lemma saddle (H : Valid p ℓ) (hn : ¬Interior p ℓ) : Saddle p ℓ (bestStep p ℓ) (optimum p ℓ) := by
  rw [(endpoint H hn).1,(endpoint H hn).2]
  let F := solution H.hp H.hp'
  have he : F.f (X p 1) = b p^2*F.f (X p 0) := by
    unfold F
    rw [value_X,value_X,pow_one,pow_zero,one_mul]
  refine ⟨F,X p 0,adm H.hp H.hp' H.hl',value_pos H.hp H.hp',?_,?_⟩
  · rw [← next H.hp H.hp']
    exact he
  intro t
  rw [← he]
  exact support H.hp H.hp' 0 t

lemma sharp (H : Valid p ℓ) (hn : ¬Interior p ℓ) :
    LineSharp p ℓ (bestStep p ℓ) (optimum p ℓ) := by
  rw [(endpoint H hn).1,(endpoint H hn).2]
  refine ⟨solution H.hp H.hp',X p,adm H.hp H.hp' H.hl',value_pos H.hp H.hp',?_⟩
  intro i
  refine ⟨next H.hp H.hp' i,?_,?_⟩
  · rw [value_X,value_X,pow_succ']
    ring
  intro t ht
  have hs := support H.hp H.hp' i t
  have hz := nonpos_of_mul_nonpos_right (by linarith only [hs,ht] :
    p/2*‖(2/(1+p)-t) • (solution H.hp H.hp').g (X p i)‖^2 ≤ 0) (half_pos H.hp)
  have he := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
  rw [next H.hp H.hp',step,step]
  rw [sub_smul,sub_eq_zero] at he
  rw [he]
end Balanced

theorem saddle (H : Valid p ℓ) : Saddle p ℓ (bestStep p ℓ) (optimum p ℓ) := by
  by_cases h : Interior p ℓ
  · exact saddle_interior h
  exact Balanced.saddle H h

theorem zig_sharp (κ : Param) (hl : 0 ≤ κ.lower) :
    LineSharp κ.p κ.lower (starStep κ) (rho κ (starZ κ)^2) := by
  let C := zig κ
  let T := (C.chain axes).trace
  obtain ⟨k,hk,he⟩ := (C.chain axes).endpoint
  refine ⟨C.model axes,C.iteratePt axes,
    ⟨T.objective_pl,T.objective_lower,T.objective_nn,⟨k.1,T.zero_at_end hk he⟩⟩,?_,?_⟩
  · rw [C.value]
    have ha := κ.ha
    positivity
  intro i
  refine ⟨?_,?_,?_⟩
  · rw [step,(C.hit axes i).1,starStep,C.step_relation]
  · rw [C.value,C.value,pow_succ']
    ring
  intro t ht
  refine C.strict_support axes hl (i+1) _ ?_ ht
  rw [step,(C.hit axes i).1,C.disp axes,real_inner_smul_right,C.ortho axes (zig_cos κ),mul_zero]

theorem convex_line_sharp (H : Valid p ℓ) (hl : 0 ≤ ℓ) :
    LineSharp p ℓ (bestStep p ℓ) (optimum p ℓ) := by
  by_cases hi : Interior p ℓ
  · have hh := zig_sharp (param hi) (by rwa [param_lower])
    rw [param_p,param_lower] at hh
    rwa [optimum_interior hi,bestStep,dite_eq_left hi]
  exact Balanced.sharp H hi

#print axioms saddle
#print axioms convex_line_sharp
end PL01.Family
