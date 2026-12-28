import Papers.TrailBid
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v : E}

variable {x b j h P Q R g k J τ p : ℝ} {T : Set ℝ} {Z : Set E} {L : Set (E × ℝ)}

omit [CompleteSpace E]
namespace Bridge
variable (w : Bridge δ x m R g b d τ) (f : Axes Z A B C x m)
  (z : Root x m R g l j h)
include w f z

lemma firstSite :
    fits (δ^2) A Z (walls A B C x m g l j h) A (EA A) := by
  have ha := w.middle z.coef
  have hm : 0 ≤ R-g := sub_nonneg.mpr w.H₀.le
  apply w.fit f l j h (r:=0) ⟨le_rfl,hm⟩ _ f.aa.ge f.az
  · rw [f.ea,f.aa];linarith
  · rw [f.ba,f.ea,star];linarith only [w.g₀]
  · rw [f.ca,f.ea,star];linarith only [w.small,w.g₀]
  · obtain ⟨hA,hB,_⟩ := coordinates f z
    simp only [Bid.vec,inner_add_left,real_inner_smul_left,hA,hB,f.aa,f.ba,f.ea]
    simp only [proposal,star]
    constructor
    · linarith only [ha,z.active]
    · linarith only [ha,z.active,mul_nonneg (sub_nonneg.mpr z.coef.2) w.b₀]
  · rw [f.ea,star]
    exact ⟨by linarith only [w.m₀,w.g₀],by linarith only [w.x₀]⟩

lemma middleSite :
    fits (δ^2) A Z (walls A B C x m g l j h)
      ((proposal x m g j h).lift A B l) (proposal x m g j h).e := by
  obtain ⟨hA,hB,hC⟩ := coordinates f z
  obtain ⟨hn,hg,_,ht⟩ := w.budget z.coef
  have hk := mul_le_mul_of_nonneg_right z.coef.2 w.m₀.le
  have hp := mul_nonneg z.coef.1 w.m₀.le
  apply w.fit f l j h (r:=alloc R g m j) ⟨hn,hg⟩ _ _ (f.orth _ _)
  · rw [hA]
    simp only [proposal,star]
    linarith
  · rw [hB]
    simp only [proposal]
    linarith only [z.extra.1]
  · rw [hC]
    simp only [proposal]
    linarith only [ht,z.extra.1]
  · have hu := w.shift z.coef ⟨hn,hg⟩ (by
      rcases le_total (j*m) (R-g) with h'|h'
      · exact Or.inl h'
      · exact Or.inr (max_eq_right (sub_nonpos.mpr h')))
    simp only [add_sub_cancel_right,sub_self,le_refl,true_and]
    exact hu
  · simp only [proposal,star]
    exact ⟨by linarith only [hp,z.extra.1],by linarith only [w.x₀,hk,z.extra.2]⟩
  · rw [hA]
    linarith only [hk,z.extra.2,hn]

lemma farSite {u : ℝ} (hu : x+m+R ≤ u*x) :
    fits (δ^2) A Z (walls A B C x m g l j h) ((endpoint x m g).lift A B u) (star x m g) := by
  obtain ⟨hA,hB,hC⟩ := axis_coordinates f g u
  have hw : 0 ≤ R-g := sub_nonneg.mpr w.H₀.le
  have hs := w.budget z.coef
  apply w.fit f l j h (r:=R-g) ⟨hw,le_rfl⟩ _ _ (f.orth _ _)
  · rw [hA,star];linarith only [hu]
  · rw [hB];linarith
  · rw [hC];linarith
  · obtain ⟨a',b',_⟩ := coordinates f z
    simp only [Bid.vec,inner_add_left,real_inner_smul_left,a',b',hA,hB]
    simp only [proposal]
    have hi := mul_le_mul_of_nonneg_left hu z.coef.1
    have hj := mul_nonneg z.coef.1 (sub_nonneg.mpr hs.2.1)
    constructor
    · linarith only [hi,hj,z.active]
    · rcases le_total (j*m) (R-g) with h'|h'
      · linarith only [hi,hj,z.active,w.shift z.coef ⟨hw,le_rfl⟩ (Or.inl h')]
      · have hz : alloc R g m j=0 := max_eq_right (sub_nonpos.mpr h')
        rw [hz]
        linarith only [hi,z.active,mul_nonneg (sub_nonneg.mpr z.coef.2) w.b₀]
  · exact ⟨le_rfl,by rw [star];linarith only [w.x₀,w.m₀,w.g₀]⟩
  · rw [hA];linarith only [hu,w.m₀,w.g₀,w.H₀]
end Bridge

end Coin.Trails
end PL01.Family
