import Papers.CragIndex
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

namespace Deck
variable (D : Deck)

lemma tip_idx (X : D.Z) : D.J (D.tip X)=0 := (D.chain.safe _ X.property).zi
lemma wt_zero {I : D.Id} (h : D.weight I=0) : I=D.head := by
  rcases I with _|⟨x|x⟩
  · rfl
  · simp [weight] at h
  · rw [weight] at h
    have := D.posOrd x
    exact (ne_of_gt (by positivity) h).elim

lemma wt_full {I : D.Id} (h : D.weight I=1) : ∃ x,I=D.tip x := by
  rcases I with _|⟨x|x⟩
  · simp [weight] at h
  · exact ⟨x,rfl⟩
  have hp := D.posOrd x
  rw [weight,div_eq_one_iff_eq (by positivity)] at h
  linarith only [hp,h]

lemma except {I : D.Id} (hw : D.weight I=1) (ht : D.time I=0) : I=D.last := by
  obtain ⟨x,rfl⟩ := D.wt_full hw
  congr 1
  exact Subtype.ext (D.chain.low _ x.property ht)

lemma weight_id (i : D.Id) (h : i≠D.head) : (1+D.J i)*D.weight i=1 := by
  rcases i with _|⟨x|x⟩
  · exact (h rfl).elim
  · change (1+D.J (D.tip x))*1=1
    rw [D.tip_idx,add_zero,mul_one]
  have hp := D.posOrd x
  change (1+(x.val:ℝ))*(1/(1+(x.val:ℝ)))=1
  field_simp

lemma idx_time (i : D.Id) : D.weight i*D.J i≤1-D.weight i := by
  by_cases h : i=D.head
  · simp [h,D.head_weight]
  linarith only [D.weight_id i h]

lemma label_mem (i : D.Id) : D.label i∈D.menu.kept D.rows := by
  rcases i with _|⟨x|x⟩
  · exact Or.inl D.prepared.star
  · exact Or.inl ⟨_,mem_image_of_mem _ x.property,rfl⟩
  exact Or.inr ⟨x.val,x.property,rfl⟩

lemma all_hit {p : Label} (hp : p∈D.menu.kept D.rows) :
    ∃ i : D.Id,D.label i=p ∧ i≠D.head := by
  rcases hp with ⟨_,⟨X,hX,rfl⟩,rfl⟩|⟨i,hi,rfl⟩
  · exact ⟨D.tip ⟨X,hX⟩,rfl,by simp [head,tip]⟩
  exact ⟨D.row ⟨i,hi⟩,rfl,by simp [head,row]⟩

lemma positive (i : D.Id) : 0≤D.fee i ∧ 0≤D.R₀ i := by
  rcases i with _|⟨x|x⟩
  · have hp := D.S.anchor
    change 0≤Mean.height (raiseLabel D.ν D.S.star) ∧ 0≤Mean.radius D.S.star
    simp only [raiseLabel,Mean.height,hp.zi]
    exact ⟨add_nonneg hp.hl (by have := D.np;positivity),hp.hr⟩
  · have hp := D.chain.safe _ x.property
    change 0≤Mean.height (raiseLabel D.ν x.val.pt) ∧ 0≤Mean.radius x.val.pt
    simp only [raiseLabel,Mean.height,hp.zi]
    exact ⟨add_nonneg hp.hl (by have := D.np;positivity),hp.hr⟩
  have h := D.prepared.rows x.val (D.pos _ x.property)
  exact ⟨h.1,h.2.1⟩

lemma tip_good {i : D.Id} (h : D.weight i=1) : 0≤D.P i+β*D.R₀ i^2 := by
  obtain ⟨x,rfl⟩ := D.wt_full h
  exact (D.chain.safe _ x.property).target

lemma zero_pt : D.P D.last=0 ∧ D.R₀ D.last=0 ∧ D.fee D.last=D.cost := by
  rw [P,R₀,fee,D.last_label]
  exact ⟨rfl,rfl,rfl⟩
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
