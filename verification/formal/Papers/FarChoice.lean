import Papers.LineConvex
import Papers.NoisyWindow
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Search
variable {p ℓ e h k t r a b z d q u v w η : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F : Smooth E} {x y V : E} {N : ℕ} {X : ℕ → E}

open Remote Ties
namespace Route
variable {D : Window p ℓ h r e} (C : Ties.Walk D q)

def vec (D : Window p ℓ h r e) (q : ℝ) (i : ℕ) := (-Ties.Walk.magnitude D q i) • axis i

lemma along (i : ℕ) (t : ℝ) :
    C.site i-t • vec D q i=C.test i t := by
  rw [vec,smul_smul,mul_neg,neg_smul,sub_neg_eq_add];rfl

lemma positive (i : ℕ) : 0<C.f (C.site i) := by
  rw [(C.center i).1]
  exact mul_pos (div_pos (pow_pos C.rate.1 i) (by norm_num)) D.start

lemma power (i : ℕ) : C.f (C.site i)=q^i*C.f (C.site 0) := by
  rw [(C.center i).1,(C.center 0).1,pow_zero];ring

lemma minimum (i : ℕ) (t : ℝ) :
    C.f (C.site (i+1))≤C.f (C.test i t) := by
  by_cases ht : t=h
  · rw [ht,C.test_local,C.next_value]
    exact mul_le_mul_of_nonneg_right C.cap (positive C i).le
  by_cases he : t=C.farStep i
  · rw [he,C.arrive]
  exact (C.exact_two i ht he).le

lemma single (hI : Ioi 0 ⊆ I) (hq : q<r) (i : ℕ) :
    Single C.model e I (C.site i) (C.site (i+1)) := by
  refine ⟨vec D q i,(C.center i).2,⟨C.farStep i,hI (D.hH.trans (C.order i)),?_⟩,?_⟩
  · rw [along,C.arrive]
  intro t _ ht
  rw [along] at ht ⊢
  by_cases h0 : t=h
  · change C.f _ ≤ C.f _ at ht
    rw [h0,C.test_local,C.next_value] at ht
    exact False.elim ((mul_lt_mul_of_pos_right hq (positive C i)).not_ge ht)
  by_cases h1 : t=C.farStep i
  · rw [h1,C.arrive]
  exact False.elim ((C.exact_two i h0 h1).not_ge ht)

theorem remote (D : Window p ℓ h r e) (hI : Ioi 0 ⊆ I) (hq : q∈Ioo 0 r) :
    All Four p ℓ e q I := by
  obtain ⟨C⟩ := D.under hq.1 hq.2.le
  exact ⟨C.model,C.site,C.admissible,positive C 0,single C hI hq.2,power C⟩

theorem touches (D : Window p ℓ h r e) (hI : Ioi 0 ⊆ I) :
    ∃ (F : Smooth Four) (X : ℕ → Four), Admissible F p ℓ ∧ 0<F.f (X 0) ∧
      (∀ i, Move F e I (X i) (X (i+1))) ∧ (∀ i,F.f (X i)=r^i*F.f (X 0)) ∧
      ∀ i, ∃ V, ‖V-F.g (X i)‖≤e*‖F.g (X i)‖ ∧ ∃ t>h,
        X (i+1)=X i-t • V ∧ X i-h • V≠X (i+1) ∧ F.f (X i-h • V)=F.f (X (i+1)) ∧
        ∀ s : ℝ,s≠h → s≠t → F.f (X (i+1))<F.f (X i-s • V) := by
  obtain ⟨C⟩ := D.build
  refine ⟨C.model,C.site,C.admissible,positive C 0,?_,power C,?_⟩
  · intro i
    refine ⟨vec D r i,(C.center i).2,⟨C.farStep i,hI (D.hH.trans (C.order i)),?_⟩,?_⟩
    · rw [along,C.arrive]
    intro s _
    rw [along]
    exact minimum C i s
  intro i
  refine ⟨vec D r i,(C.center i).2,C.farStep i,C.order i,?_,?_,?_,?_⟩
  · rw [along,C.arrive]
  · rw [along]
    exact fun hh => (C.order i).ne (C.inject i (hh.trans (C.arrive i).symm))
  · rw [along];exact C.test_exact i
  intro s h₁ h₂
  rw [along];exact C.exact_two i h₁ h₂
end Route

theorem wall (H : Interior p ℓ) (hl : ℓ<0) (he : 0≤e) (he' : e<1)
    (B : Best p ℓ e h) : Nonempty (Window p ℓ h (factorSq p ℓ h e) e) := by
  obtain ⟨κ',b,d,⟨O⟩⟩ := ScalePath.optimal H he he' B
  have hm : 0 < (param H).m := div_pos (neg_pos.mpr hl) (by linarith : 0<1-ℓ)
  have hw := O.window hm (by rw [param_lower];exact ⟨H.hl,hl⟩)
  rwa [param_p,param_lower,sq_amplitude H.valid he] at hw

end Relative.Search
end PL01.Family
