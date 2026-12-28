import Family.Balanced
/-! Exact line search for any search domain containing the optimal fixed step.
No existence assumption on line minima for the one-step minimax identity. -/
open Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L μ ν f₀ p ℓ : ℝ} {f : E → ℝ} {g : E → E} {I : Set ℝ}

def lineRate (L μ ν : ℝ) := optimum (μ/L) (ν/L)

lemma optimum_nn (p ℓ : ℝ) : 0 ≤ optimum p ℓ := by
  rw [optimum,rate]
  split_ifs <;> exact sq_nonneg _

lemma optimal_pos (H : Range L μ ν) : 0 < optimal L μ ν :=
  div_pos (zero_lt_one.trans_le (bestStep_mem H.valid).1) H.pos

theorem best_bound (H : Range L μ ν) (B : Objective f g L μ f₀) (hl : Lower f g ν) (x : E) :
    f (gd (optimal L μ ν) g x)-f₀ ≤ lineRate L μ ν*(f x-f₀) := by
  have h := global_upper H B hl (optimal L μ ν) x 1
  rw [Function.iterate_one,pow_one,optimal,div_mul_cancel₀ _ H.pos.ne'] at h
  exact h

lemma unscale (_hL : 0 < L) (F : Smooth E) (γ : ℝ) :
    gd γ (fun v => L • F.g v) = step F (γ*L) := by
  ext y
  rw [gd,step,smul_smul]

theorem global_saddle (H : Range L μ ν) :
    ∃ (f : Plane → ℝ) (g : Plane → Plane) (x : Plane),
      Objective f g L μ 0 ∧ Lower f g ν ∧ (∃ u, f u=0) ∧ 0 < f x ∧
      f (gd (optimal L μ ν) g x) = lineRate L μ ν*f x ∧
      ∀ γ : ℝ, lineRate L μ ν*f x + μ/2*‖(optimal L μ ν-γ) • g x‖^2 ≤ f (gd γ g x) := by
  obtain ⟨F,x,A,hx,h0,hs⟩ := saddle H.valid
  obtain ⟨u,hu⟩ := A.attains
  have hL := H.pos
  refine ⟨_,_,x,scale_obj hL A.pl A.nn,scale_lower hL A.lower,
    ⟨u,by rw [hu,mul_zero]⟩,mul_pos hL hx,?_,?_⟩
  · rw [unscale hL,optimal,div_mul_cancel₀ _ hL.ne',h0,lineRate]
    ring
  intro γ
  rw [unscale hL,smul_smul,sub_mul,optimal,div_mul_cancel₀ _ hL.ne',lineRate]
  have hh := mul_le_mul_of_nonneg_left (hs (γ*L)) hL.le
  rw [mul_add,mul_left_comm L,mul_assoc L (μ/L/2) _ |>.symm,
    ← mul_div_assoc L (μ/L),mul_div_cancel₀ _ hL.ne'] at hh
  exact hh

def lineInfs (L μ ν : ℝ) (I : Set ℝ) : Set ℝ :=
  { y | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : E → ℝ) (g : E → E) (f₀ : ℝ) (x : E),
    Objective f g L μ f₀ ∧ Lower f g ν ∧ IsGLB (Set.range f) f₀ ∧ f₀ < f x ∧
      y = sInf ((fun t => (f (gd t g x)-f₀)/(f x-f₀)) '' I) }

theorem line_infimum (H : Range L μ ν) (hi : optimal L μ ν ∈ I) :
    IsGreatest (lineInfs L μ ν I) (lineRate L μ ν) := by
  constructor
  · obtain ⟨f,g,x,B,hL,⟨u,hu⟩,hx,he,hh⟩ := global_saddle H
    refine ⟨Plane,inferInstance,inferInstance,inferInstance,f,g,0,x,B,hL,?_,hx,?_⟩
    · exact IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩
    apply Eq.symm
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨_,hi,by simp only [he,sub_zero,mul_div_cancel_right₀ _ hx.ne']⟩
    rintro _ ⟨γ,_,rfl⟩
    simp only [sub_zero,le_div_iff₀ hx]
    exact (le_add_of_nonneg_right (mul_nonneg (half_pos H.hp).le (sq_nonneg _))).trans (hh γ)
  rintro _ ⟨E,instE,instI,instC,f,g,f₀,x,B,hL,_,hx,rfl⟩
  apply le_trans (csInf_le _ (mem_image_of_mem _ hi))
  · exact (div_le_iff₀ (sub_pos.mpr hx)).mpr (best_bound H B hL x)
  refine ⟨0,?_⟩
  rintro _ ⟨γ,_,rfl⟩
  exact div_nonneg (sub_nonneg.mpr (B.lower _)) (sub_pos.mpr hx).le

def LineMove (f : E → ℝ) (g : E → E) (I : Set ℝ) (x y : E) : Prop :=
  ∃ h ∈ I, y=gd h g x ∧ ∀ t ∈ I, f y ≤ f (gd t g x)

theorem line_upper (H : Range L μ ν) (hi : optimal L μ ν ∈ I)
    (B : Objective f g L μ f₀) (hl : Lower f g ν)
    (x : ℕ → E) (N : ℕ) (h : ∀ i < N, LineMove f g I (x i) (x (i+1))) :
    f (x N)-f₀ ≤ lineRate L μ ν^N*(f (x 0)-f₀) := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨_,_,_,hh⟩ := h N (Nat.lt_succ_self N)
    have hh' := (sub_le_sub_right (hh _ hi) f₀ : f (x (N+1))-f₀ ≤ f (gd (optimal L μ ν) g (x N))-f₀)
    rw [pow_succ',mul_assoc]
    exact (hh'.trans (best_bound H B hl (x N))).trans
      (mul_le_mul_of_nonneg_left (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (optimum_nn _ _))

theorem global_line_sharp (H : Range L μ ν) (hl : 0 ≤ ν) (hi : optimal L μ ν ∈ I) :
    ∃ (f : Plane → ℝ) (g : Plane → Plane) (x : ℕ → Plane),
      Objective f g L μ 0 ∧ Lower f g ν ∧ (∃ u, f u=0) ∧ 0 < f (x 0) ∧
      ∀ i : ℕ, x (i+1)=gd (optimal L μ ν) g (x i) ∧
        (∀ y, LineMove f g I (x i) y ↔ y = x (i+1)) ∧
        f (x i) = lineRate L μ ν^i*f (x 0) := by
  obtain ⟨F,x,A,hx,hh⟩ := convex_line_sharp H.valid (div_nonneg hl H.pos.le)
  obtain ⟨u,hu⟩ := A.attains
  have hL := H.pos
  refine ⟨_,_,x,scale_obj hL A.pl A.nn,scale_lower hL A.lower,
    ⟨u,by rw [hu,mul_zero]⟩,mul_pos hL hx,?_⟩
  intro i
  have he : x (i+1) = gd (optimal L μ ν) (fun v => L • F.g v) (x i) := by
    rw [unscale hL,optimal,div_mul_cancel₀ _ hL.ne']
    exact (hh i).1
  refine ⟨he,?_,?_⟩
  · intro y
    constructor
    · rintro ⟨t,_,ht,hmin⟩
      have ht' := hmin _ hi
      rw [← he] at ht'
      rw [ht,unscale hL] at ht' ⊢
      exact (hh i).2.2 _ (le_of_mul_le_mul_left ht' hL)
    rintro rfl
    refine ⟨_,hi,he,?_⟩
    intro t _
    rw [unscale hL]
    apply mul_le_mul_of_nonneg_left _ hL.le
    exact le_of_not_gt (fun ht => ht.ne (congrArg F.f ((hh i).2.2 _ ht.le)))
  clear he
  induction i with
  | zero => simp
  | succ i ih =>
    rw [(hh i).2.1,pow_succ',mul_assoc,← ih,lineRate,mul_left_comm]

def lineResults (L μ ν : ℝ) (I : Set ℝ) (N : ℕ) : Set ℝ :=
  { y | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : E → ℝ) (g : E → E) (f₀ : ℝ) (x : ℕ → E),
    Objective f g L μ f₀ ∧ Lower f g ν ∧ IsGLB (Set.range f) f₀ ∧ f₀ < f (x 0) ∧
      (∀ i < N, LineMove f g I (x i) (x (i+1))) ∧ y = (f (x N)-f₀)/(f (x 0)-f₀) }

theorem convex_line_worst (H : Range L μ ν) (hl : 0 ≤ ν) (hi : optimal L μ ν ∈ I) (N : ℕ) :
    IsGreatest (lineResults L μ ν I N) (lineRate L μ ν^N) := by
  constructor
  · obtain ⟨f,g,x,B,hL,⟨u,hu⟩,hx,hh⟩ := global_line_sharp H hl hi
    refine ⟨Plane,inferInstance,inferInstance,inferInstance,f,g,0,x,B,hL,?_,hx,?_,?_⟩
    · exact IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩
    · exact fun i _ => ((hh i).2.1 _).mpr rfl
    · rw [(hh N).2.2,sub_zero,sub_zero,mul_div_cancel_right₀ _ hx.ne']
  rintro _ ⟨E,instE,instI,instC,f,g,f₀,x,B,hL,_,hx,hh,rfl⟩
  exact (div_le_iff₀ (sub_pos.mpr hx)).mpr (line_upper H hi B hL x N hh)

theorem line_one (H : Range L μ ν) (hi : optimal L μ ν ∈ I) :
    IsGreatest (lineResults L μ ν I 1) (lineRate L μ ν) := by
  constructor
  · obtain ⟨f,g,x,B,hL,⟨u,hu⟩,hx,he,hh⟩ := global_saddle H
    let X : ℕ → Plane := fun i => if i=0 then x else gd (optimal L μ ν) g x
    refine ⟨Plane,inferInstance,inferInstance,inferInstance,f,g,0,X,B,hL,?_,hx,?_,?_⟩
    · exact IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩
    · intro i hi'
      obtain rfl : i=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi')
      refine ⟨_,hi,rfl,?_⟩
      intro t _
      change f (gd (optimal L μ ν) g x) ≤ f (gd t g x)
      rw [he]
      exact (le_add_of_nonneg_right (mul_nonneg (half_pos H.hp).le (sq_nonneg _))).trans (hh t)
    simp [X,he,hx.ne']
  rintro _ ⟨E,instE,instI,instC,f,g,f₀,x,B,hL,_,hx,hh,rfl⟩
  have he := line_upper H hi B hL x 1 hh
  rw [pow_one] at he
  exact (div_le_iff₀ (sub_pos.mpr hx)).mpr he

#print axioms line_infimum
#print axioms convex_line_worst
#print axioms line_one
end PL01.Family
