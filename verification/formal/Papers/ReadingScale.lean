import Papers.ReadingLimit
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

namespace Lists
variable {l : List ℝ}

lemma scale_reading (F : Smooth E) (x : E) (hs : 0<s) (u v : E)
    (A : Step F.g h e (Ultra.loc x s u) (Ultra.loc x s v)) :
    Step (Ultra.G F x s) h e u v := by
  have H (y : E) : s • Ultra.G F x s y=F.g (Ultra.loc x s y) :=
    smul_inv_smul₀ hs.ne' _
  apply le_of_mul_le_mul_left _ hs
  rw [mul_left_comm s (|h| *e),← Real.norm_of_nonneg hs.le,← norm_smul,← norm_smul,Real.norm_of_nonneg hs.le,H]
  have hu : s • (v-(u-h • Ultra.G F x s u))=
      Ultra.loc x s v-(Ultra.loc x s u-h • F.g (Ultra.loc x s u)) := by
    rw [smul_sub,smul_sub,smul_comm s h,H]
    unfold Ultra.loc
    abel
  rwa [hu]

lemma reduce_walk (F : Smooth E) (x : E) (hs : 0<s) (u v : E)
    (A : walk F.g e (Ultra.loc x s u) (Ultra.loc x s v) l) :
    walk (Ultra.G F x s) e u v l := by
  induction l generalizing u with
  | nil =>
    rw [walk] at A ⊢
    have ht := Ultra.loc_sub x s u v
    rw [A,sub_self,eq_comm,smul_eq_zero] at ht
    exact sub_eq_zero.mp (ht.resolve_left hs.ne')
  | cons h l ih =>
    obtain ⟨q,B,C⟩ := A
    have hq : q=Ultra.loc x s (s⁻¹ • (q-x)) := by
      rw [Ultra.loc,smul_inv_smul₀ hs.ne'];abel
    rw [hq] at B C
    exact ⟨_,scale_reading F x hs u _ B,ih _ C⟩

lemma normalized_eq (H : Valid p ℓ) (e : ℝ) (l : List ℝ) :
    normalized.{u} p ℓ e l=scores.{u} p ℓ e l := by
  ext r
  constructor
  · rintro ⟨M,y,hw,rfl⟩
    obtain ⟨o,_,ho,_⟩ := terminal_rate H.hp H.hp' zero_lt_one one_lt_two M.pl M.nn 0
    exact ⟨M.V,inferInstance,inferInstance,inferInstance,M.F,0,y,⟨M.pl,M.lower,M.nn,o,ho⟩,
      M.start.symm ▸ zero_lt_one,hw,by rw [M.start,div_one]⟩
  rintro ⟨V,_,_,_,G,u,v,U,hu,A,rfl⟩
  let s := √(G.f u)
  have hs : 0<s := sqrt_pos.mpr hu
  have hx : G.f u=s^2 := (sq_sqrt hu.le).symm
  let M := Ultra.reduce U.pl U.lower U.nn hs hx
  let y := s⁻¹ • (v-u)
  have hy : Ultra.loc u s y=v := by
    unfold Ultra.loc y
    rw [smul_inv_smul₀ hs.ne'];abel
  refine ⟨M,y,?_,?_⟩
  · change walk (Ultra.G G u s) e 0 y l
    apply reduce_walk G u hs 0 y
    rw [hy,Ultra.loc,smul_zero,add_zero]
    exact A
  change G.f (Ultra.loc u s y)/s^2=G.f v/G.f u
  rw [hy,hx]

lemma walk_exists (F : Smooth E) (x : E) (he : 0≤e) (l : List ℝ) :
    ∃ y, walk F.g e x y l := by
  induction l generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons h l ih =>
    obtain ⟨y,Y⟩ := ih (x-h • F.g x)
    exact ⟨y,_,by rw [Step,sub_self,norm_zero];positivity,Y⟩

theorem greatest (H : Valid p ℓ) (he : 0≤e) (l : List ℝ) :
    IsGreatest (scores.{0} p ℓ e l) (worst p ℓ e l) := by
  have h := compact.{0} p ℓ he l
  rw [normalized_eq H] at h
  have hn : (scores.{0} p ℓ e l).Nonempty := by
    obtain ⟨F,x,pl,hl,hf,h0,hx,_⟩ := (exact_rate.{0} H 0).sharp
    obtain ⟨y,Y⟩ := walk_exists F x he l
    exact ⟨_,Plane,inferInstance,inferInstance,inferInstance,F,x,y,⟨pl,hl,hf,h0⟩,hx,Y,rfl⟩
  exact h.isGreatest_sSup hn

end Lists

end Relative.Saturated
end PL01.Family
