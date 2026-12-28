import Family.Change
/-! Sharp exact line search for every finite time on the full PL class, including negative lower curvature. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Remote
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable [CompleteSpace E] [CompleteSpace V]
variable {K p ℓ t s δ : ℝ} {x y : E} {A : Motion E V} {F : Smooth V}
open ContinuousLinearMap

variable {L μ ν q : ℝ} {I : Set ℝ}

theorem normalized_realizes (hi : Interior p ℓ) (hl : ℓ < 0)
    (hq : q ∈ Ioo 0 (optimum p ℓ)) : Realizes p ℓ q := by
  rw [optimum_interior hi] at hq
  obtain ⟨k,hp,he,hQ⟩ := improve_param (param hi) hq.2
  rw [param_p] at hp
  rw [param_lower] at he
  obtain ⟨D⟩ := smaller_saddle k hq.1 hQ.le
  rw [he] at D
  exact seed_to_orbit D hi.hp hi.hp' hp hl

def Run (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L μ ν q : ℝ) (I : Set ℝ) : Prop :=
  ∃ (f : E → ℝ) (g : E → E) (x : ℕ → E),
    Objective f g L μ 0 ∧ Lower f g ν ∧ (∃ u, f u=0) ∧ 0 < f (x 0) ∧
      ∀ i : ℕ, (∀ y, LineMove f g I (x i) y ↔ y=x (i+1)) ∧ f (x i)=q^i*f (x 0)

lemma scale_realizes (H : Range L μ ν) (h : Realizes (μ/L) (ν/L) q) (hI : Ioi 0 ⊆ I) :
    Run Four L μ ν q I := by
  obtain ⟨F,x,A,hx,hh⟩ := h
  obtain ⟨u,hu⟩ := A.attains
  have hL := H.pos
  refine ⟨_,_,x,scale_obj hL A.pl A.nn,scale_lower hL A.lower,⟨u,by rw [hu,mul_zero]⟩,
    mul_pos hL hx,?_⟩
  intro i
  obtain ⟨hv,⟨t,ht,he⟩,hs⟩ := hh i
  have he' : x (i+1)=gd (t/L) (fun y => L • F.g y) (x i) := by
    rw [unscale hL,div_mul_cancel₀ _ hL.ne',he]
  have hi : t/L ∈ I := hI (div_pos ht hL)
  refine ⟨?_,by rw [hv,mul_left_comm]⟩
  intro y
  constructor
  · rintro ⟨s,_,rfl,hm⟩
    have hn := hm _ hi
    rw [← he',unscale hL] at hn
    rw [unscale hL]
    exact of_not_not (fun hne => (hs _ hne).not_ge (le_of_mul_le_mul_left hn hL))
  rintro rfl
  refine ⟨t/L,hi,he',?_⟩
  intro s _
  rw [unscale hL]
  apply mul_le_mul_of_nonneg_left _ hL.le
  by_cases hh : step F (s*L) (x i) = x (i+1)
  · rw [hh]
  exact (hs _ hh).le

theorem many_steps (H : Range L μ ν) (hp : μ < L) (hl : ν < 0)
    (hq : q ∈ Ioo 0 (lineRate L μ ν)) (hI : Ioi 0 ⊆ I) : Run Four L μ ν q I := by
  have hi := Range.valid H
  have hν := div_neg_of_neg_of_pos hl H.pos
  have hi' : Interior (μ/L) (ν/L) :=
    ⟨hi.hp,(div_lt_one H.pos).mpr hp,hi.hl,hν.trans hi.hp⟩
  exact scale_realizes H (normalized_realizes hi' hν hq) hI

lemma plane_run (H : Range L μ ν) (hi : optimal L μ ν ∈ I)
    (hl : 0 ≤ ν ∨ μ=L) : Run Plane L μ ν (lineRate L μ ν) I := by
  rcases hl with hl|hl
  · obtain ⟨f,g,x,A,h₁,h₂,h₃,h₄⟩ := global_line_sharp H hl hi
    exact ⟨f,g,x,A,h₁,h₂,h₃,fun i => (h₄ i).2⟩
  have hn : ¬Interior (μ/L) (ν/L) := by
    intro he
    exact ((div_lt_one H.pos).mp he.hp').ne hl
  obtain ⟨F,x,A,hx,hh⟩ := Balanced.sharp H.valid hn
  obtain ⟨u,hu⟩ := A.attains
  have hL := H.pos
  refine ⟨_,_,x,scale_obj hL A.pl A.nn,scale_lower hL A.lower,⟨u,by rw [hu,mul_zero]⟩,
    mul_pos hL hx,?_⟩
  intro i
  have he : x (i+1) = gd (optimal L μ ν) (fun v => L • F.g v) (x i) := by
    rw [unscale hL,optimal,div_mul_cancel₀ _ hL.ne']
    exact (hh i).1
  constructor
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

end PL01.Family.Remote
namespace PL01.Family
open Remote
variable {L μ ν q : ℝ} {I : Set ℝ}

/-- Unique line minimizer at every iteration, including all subsequent iterations. -/
def uniqueLineResults (L μ ν : ℝ) (I : Set ℝ) (N : ℕ) : Set ℝ :=
  { y | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E) (f : E → ℝ) (g : E → E) (f₀ : ℝ) (x : ℕ → E),
    Objective f g L μ f₀ ∧ Lower f g ν ∧ IsGLB (Set.range f) f₀ ∧ f₀ < f (x 0) ∧
      (∀ i : ℕ, ∀ z, LineMove f g I (x i) z ↔ z=x (i+1)) ∧
        y=(f (x N)-f₀)/(f (x 0)-f₀) }

lemma unique_sub (N : ℕ) : uniqueLineResults L μ ν I N ⊆ lineResults L μ ν I N := by
  rintro _ ⟨E,a,b,c,f,g,f₀,x,H,h₁,h₂,h₃,h₄,he⟩
  exact ⟨E,a,b,c,f,g,f₀,x,H,h₁,h₂,h₃,fun i _ => (h₄ i _).2 rfl,he⟩

lemma run_mem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (h : Run E L μ ν q I) (N : ℕ) : q^N ∈ uniqueLineResults L μ ν I N := by
  obtain ⟨f,g,x,B,hL,⟨u,hu⟩,hx,hh⟩ := h
  refine ⟨E,inferInstance,inferInstance,inferInstance,f,g,0,x,B,hL,?_,hx,fun i => (hh i).1,?_⟩
  · exact IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩
  rw [(hh N).2,sub_zero,sub_zero,mul_div_cancel_right₀ _ hx.ne']

/-- Sharp supremum at every finite horizon. The search domain must contain all positive steps. -/
theorem exact_line (H : Range L μ ν) (hI : Ioi 0 ⊆ I) (N : ℕ) :
    IsLUB (lineResults L μ ν I N) (lineRate L μ ν^N) ∧
    IsLUB (uniqueLineResults L μ ν I N) (lineRate L μ ν^N) := by
  have hi : optimal L μ ν ∈ I := hI (optimal_pos H)
  have hu : lineRate L μ ν^N ∈ upperBounds (lineResults L μ ν I N) := by
    rintro _ ⟨E,a,b,c,f,g,f₀,x,B,hL,_,hx,hh,rfl⟩
    exact (div_le_iff₀ (sub_pos.mpr hx)).mpr (line_upper H hi B hL x N hh)
  have hr {b : ℝ} (hb : b ∈ upperBounds (uniqueLineResults L μ ν I N)) : lineRate L μ ν^N ≤ b := by
    by_cases h : 0 ≤ ν ∨ μ=L
    · exact hb (run_mem (plane_run H hi h) N)
    push Not at h
    have hp := H.hp'.lt_of_ne h.2
    have hm : Interior (μ/L) (ν/L) :=
      ⟨H.valid.hp,(div_lt_one H.pos).mpr hp,H.valid.hl,
        (div_neg_of_neg_of_pos h.1 H.pos).trans H.valid.hp⟩
    have hq : 0 < lineRate L μ ν := by
      rw [lineRate,optimum_interior hm]
      exact (optimum_mem (param hm)).1
    apply le_of_tendsto ((tendsto_id.mono_left nhdsWithin_le_nhds).pow N :
      Tendsto (fun q : ℝ => q^N) (𝓝[<] (lineRate L μ ν)) (𝓝 (lineRate L μ ν^N)))
    filter_upwards [Ioo_mem_nhdsLT hq] with q hq'
    exact hb (run_mem (many_steps H hp h.1 hq' hI) N)
  exact ⟨⟨hu,fun _ hb => hr (fun _ he => hb (unique_sub N he))⟩,
    ⟨fun _ he => hu (unique_sub N he),fun _ hb => hr hb⟩⟩

#print axioms Remote.many_steps
#print axioms exact_line
end PL01.Family
