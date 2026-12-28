import Papers.FennelResults
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Search
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L μ ν : ℝ} {f : E → ℝ} {g : E → E} {I : Set ℝ} {N : ℕ}

theorem one_step (H : Range L μ ν) (hI : Ici 0 ⊆ I) :
    IsGreatest (finiteUnique L μ ν I 1) (lineRate L μ ν) ∧
    IsGreatest (nearestResults L μ ν I 1) (lineRate L μ ν) := by
  obtain ⟨f,g,x,B,hL,⟨u,hu⟩,hx,he,hf⟩ := global_saddle H
  let y := gd (optimal L μ ν) g x
  have hm (t : ℝ) : f y≤f (gd t g x) :=
    he.le.trans ((le_add_of_nonneg_right
      (mul_nonneg (half_pos H.hp).le (sq_nonneg _))).trans (hf t))
  have hy : ∀ z, LineMove f g I x z ↔ z=y := by
    intro z
    constructor
    · rintro ⟨t,_,rfl,ht⟩
      have hi := ht _ (hI (optimal_pos H).le)
      rw [he] at hi
      have hz : ‖(optimal L μ ν-t) • g x‖=0 := by
        by_contra hn
        linarith only [hf t,hi,mul_pos (half_pos H.hp) (sq_pos_of_ne_zero hn)]
      have hb := norm_eq_zero.mp hz
      unfold y gd
      rw [sub_smul,sub_eq_zero] at hb
      rw [hb]
    rintro rfl
    exact ⟨_,hI (optimal_pos H).le,rfl,fun r _ => hm r⟩
  let X := fun i : ℕ => if i=0 then x else y
  have h : lineRate L μ ν∈finiteUnique L μ ν I 1 := by
    refine ⟨Plane,inferInstance,inferInstance,inferInstance,f,g,0,X,B,hL,
      IsLeast.isGLB ⟨⟨u,hu⟩,by rintro _ ⟨w,rfl⟩;exact B.lower w⟩,hx,?_,?_⟩
    · intro i hi
      have : i=0 := by omega
      subst i
      exact hy
    change _=(f y-0)/(f x-0)
    rw [show f y=_ from he,sub_zero,sub_zero,mul_div_cancel_right₀ _ hx.ne']
  have hs := all_rules H hI 1
  rw [pow_one] at hs
  exact ⟨⟨h,hs.2.1.1⟩,nearest hI h,hs.2.2.1⟩

theorem criterion (H : Range L μ ν) (hI : Ici 0 ⊆ I) (hN : 2≤N)
    (hi : Interior (μ/L) (ν/L)) (hm : 0<(param hi).m) :
    (lineRate L μ ν^N∈finiteUnique L μ ν I N ↔ (param hi).Xi≤1) ∧
    (lineRate L μ ν^N∈nearestResults L μ ν I N ↔ (param hi).Xi≤1) :=
  ⟨(finite_iff H hI hN).trans (chosen_iff hi hm),(nearest_iff H hI hN).trans (chosen_iff hi hm)⟩

end PL01.Family.Search
