import Papers.SpruceSource
import Papers.OasisHalf
import Papers.SpruceCorner
import Papers.SpruceLowRate
import Papers.SpruceHighRate
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

lemma dBound (h : p∈partI 0 p₃) : coordinate p∈Ioc (0:ℝ) Delta.mark :=
  ⟨coordinate_pos h.2.1 h.2.2,(coord_to ordered.1.le h.2).mpr h.1.2⟩
lemma gBound (h : p∈partI p₃ p₂) : coordinate p∈Icc Delta.mark Gamma.mark :=
  ⟨(coord_from ordered.1.le h.2).mpr h.1.1,(coord_to (ordered.1.trans ordered.2.1).le h.2).mpr h.1.2⟩
lemma bBound (h : p∈partI p₂ p₁) : coordinate p∈Icc Gamma.mark Beta.mark :=
  ⟨(coord_from (ordered.1.trans ordered.2.1).le h.2).mpr h.1.1,
   (coord_to ((ordered.1.trans ordered.2.1).trans ordered.2.2.1).le h.2).mpr h.1.2⟩
lemma aBound (h : p∈partI p₁ (1/2)) : coordinate p∈Icc Beta.mark 1 :=
  ⟨(coord_from ((ordered.1.trans ordered.2.1).trans ordered.2.2.1).le h.2).mpr h.1.1,
    (half_coord h.2.1 h.1.2).2⟩
lemma uBound (h : p∈partI (1/2) 1) : 1-p∈Ioc (0:ℝ) (1/2) :=
  ⟨by linarith [h.2.2],by linarith [h.1.1]⟩

lemma smallMatch (h : p∈partI 0 p₃) : chosen p=Delta.shape (coordinate p) := by
  have ho := pOrder
  have ht : p≤1/2 := by
    obtain ⟨hA,hB,hC,hD,hE⟩ := ho
    linarith [h.1.2]
  rw [chosen,ite_eq_left ht,lowChart,firstHalf,ite_eq_left (dBound h).2]
lemma secondMatch (h : p∈partI p₃ p₂) : chosen p=Gamma.shape (coordinate p) := by
  have he := gBound h
  have ht : p≤1/2 := by
    obtain ⟨hA,hB,hC,hD,hE⟩ := pOrder
    linarith [h.1.2]
  rw [chosen,ite_eq_left ht,lowChart,firstHalf]
  split
  next hl =>
    rw [le_antisymm hl he.1]
    exact JoinThree.same_shape.symm
  rw [ite_eq_left he.2]
lemma thirdMatch (h : p∈partI p₂ p₁) : Same (chosen p) (Beta.shape (coordinate p)) := by
  have he := bBound h
  have ht : p≤1/2 := by
    obtain ⟨hA,hB,hC,hD,hE⟩ := pOrder
    linarith [h.1.2]
  have hd := ordered.2.1.trans_le he.1
  rw [chosen,ite_eq_left ht,lowChart,firstHalf,ite_eq_right hd.not_ge]
  split
  next hl =>
    rw [le_antisymm hl he.1]
    exact ⟨JoinTwo.value,JoinTwo.price⟩
  rw [midShape,ite_eq_left he.2]
  exact ⟨rfl,rfl⟩
lemma fourthMatch (h : p∈partI p₁ (1/2)) : chosen p=Alpha.shape (coordinate p) := by
  have he := aBound h
  have hg := ordered.2.2.1.trans_le he.1
  have hd := ordered.2.1.trans hg
  rw [chosen,ite_eq_left h.1.2,lowChart,firstHalf,ite_eq_right hd.not_ge,
    ite_eq_right hg.not_ge,midShape]
  split
  next hl => rw [le_antisymm hl he.1,sameFirst]
  rfl
lemma lastMatch (h : p∈partI (1/2) 1) : chosen p=Upper.shape (1-p) := by
  rcases h.1.1.eq_or_lt with hh|hh
  · subst p
    have he : 1/2∈partI p₁ (1/2) := by
      obtain ⟨_,_,_,h₁,h₂⟩ := pOrder
      exact ⟨⟨(h₁.trans h₂).le,le_rfl⟩,by norm_num,by norm_num⟩
    rw [fourthMatch he,show coordinate (1/2)=1 by norm_num [coordinate],
      show (1:ℝ)-1/2=1/2 by norm_num,JoinHalf.same_shape]
  rw [chosen,ite_eq_right hh.not_ge]

end PL01.Family.TwoQuery.Slate
