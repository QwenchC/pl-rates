import Papers.MeanStrict
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}

lemma raise_goal (M : Menu) (ν : ℝ) (p : Label) :
    (raiseMenu M ν).gain (raiseLabel ν p)=M.gain p := rfl

theorem Raw.prepare (F : Raw M) (hn : 0<ν) : Prepared (raiseMenu M ν) := by
  have hs := F.zero _ F.star
  have nn (p : Label) (hp : p∈M.all) : 0≤ idx p := by
    rcases hp with h|⟨i,hi,rfl⟩
    · exact (F.zero _ h).ge
    rw [label_idx];exact_mod_cast (mem_Ioi.mp hi).le
  have hc : ContinuousOn (raiseLabel ν) M.zeros := by
    intro p hp
    have he : 1+idx p≠0 := by rw [F.zero _ hp];norm_num
    apply ContinuousAt.continuousWithinAt
    unfold raiseLabel
    fun_prop (disch:=first | exact he | exact pow_ne_zero _ he)
  refine ⟨F.c,F.x,F.α,hn,F.compact.image_of_continuousOn hc,?_,
    ⟨_,F.star,rfl⟩,raise_cluster F.cluster hs,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact F.zero q hq
  · rintro _ ⟨q,hq,rfl⟩ he
    change slack (raiseLabel ν q) (raiseLabel ν M.star)=0 at he
    rw [raise_zero_pair (F.zero _ hq) hs] at he
    exact F.contact q hq he
  · obtain ⟨l,hl⟩ := F.far
    exact ⟨l+ν,_,hl,raise_zero ν l⟩
  · intro i hi
    have hx : 0<(i:ℝ) := by exact_mod_cast hi
    obtain ⟨hl,hr,he⟩ := F.rows _ hi
    simp only [raiseMenu,raiseRow]
    exact ⟨add_nonneg hl (by positivity),hr,add_nonneg he (by positivity)⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := raise_all hp
    exact F.goal q hq
  intro j hj p hp
  obtain ⟨q,hq,rfl⟩ := raise_all hp
  rw [raise_label]
  have hn' : 0< idx (M.label j) := by rw [label_idx];exact_mod_cast hj
  apply raise_margin (nn _ hq) hn'
  have e := mul_le_mul_of_nonneg_left (F.source _ hj _ hq) hn'.le
  change 0≤ idx (M.label j)*slack q (M.label j)-
    (1+idx (M.label j))*(idx (M.label j)-idx q)*((j:ℝ)*(M.row j).e)
  rw [label_idx] at e ⊢
  linarith only [e]

end PL01.Family.Coin.Noise.Mean
