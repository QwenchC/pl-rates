import Papers.CairnPlanes
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
variable {ι : Type} [Fintype ι] {P : ι → ℝ} {T : ι → Base}

def mix (ρ : ι → ℝ) (v : ι → Base) := ∑ i,ρ i • v i
lemma mix_add (ρ : ι → ℝ) (f g : ι → Base) :
    mix ρ (fun i => f i+g i)=mix ρ f+mix ρ g := by simp only [mix,smul_add,sum_add_distrib]
lemma mix_const {ρ : ι → ℝ} (h : Prob ρ) (v : Base) :
    mix ρ (fun _ => v)=v := by rw [mix,←sum_smul,h.total,one_smul]
lemma mix_scale (ρ f : ι → ℝ) (v : Base) :
    mix ρ (fun i => f i • v)=avg ρ f • v := by simp only [mix,avg,smul_smul,sum_smul]
lemma scale_mix (ρ : ι → ℝ) (v : ι → Base) (x : ℝ) :
    mix ρ (fun i => x • v i)=x • mix ρ v := by
  rw [mix,mix,Finset.smul_sum]
  exact sum_congr rfl (fun _ _ => smul_comm _ _ _)
lemma mix_inner (ρ : ι → ℝ) (v : ι → Base) (x : Base) :
    avg ρ (fun i => ⟪v i,x⟫)=⟪mix ρ v,x⟫ := by
  simp only [avg,mix,sum_inner,real_inner_smul_left]
lemma inner_mix (ρ : ι → ℝ) (v : ι → Base) (x : Base) :
    avg ρ (fun i => ⟪x,v i⟫)=⟪x,mix ρ v⟫ := by
  simp only [avg,mix,inner_sum,real_inner_smul_right]
lemma mix_div (ρ f : ι → ℝ) (v : Base) (x : ℝ) :
    mix ρ (fun i => (f i/x) • v)=((avg ρ f)/x) • v := by rw [mix_scale,avg_dvd]

lemma mix_push (ρ f g : ι → ℝ) :
    mix ρ (fun i => push (f i) (g i))=push (avg ρ f) (avg ρ g) := by
  have he (p t : ℝ) : push p t=p • ((1/Y) • e₁)+t • ((-1/(a*X)) • e₂) := by
    unfold push quad
    simp only [zero_smul,zero_add,add_zero,smul_smul]
    module
  simp only [he,mix_add,mix_scale]

lemma mixed (γ s : ℝ) (h : Prob ρ) :
    mix ρ (D.plane γ s)=D.reply γ s ρ := by
  unfold plane
  simp only [mix_add,mix_const h,mix_scale,scale_mix,mix_push,reply,balance,Pbar,
    avg_scale,Rbar]
  rw [show avg ρ (D.split s)=D.track s ρ from by unfold split track b₀ clock;rw [avg_sub,avg_dvd,avg_scale]]

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
