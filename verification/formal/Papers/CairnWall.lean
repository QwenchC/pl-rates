import Papers.CairnMinimize
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
variable (D : Deck)

def lift (γ s l : ℝ) (ρ : D.Id → ℝ) := l • e₀+D.reply γ s ρ
def dual (γ s l : ℝ) (ρ : D.Id → ℝ) (i : D.Id) := s^2*D.slow i+
  ⟪D.plane γ s i,D.lift γ s l ρ-D.spike γ s⟫
def tag (γ s l : ℝ) (ρ : D.Id → ℝ) := ⟪D.diff γ s,D.lift γ s l ρ-D.spike γ s⟫/s^2
def level (γ s l : ℝ) (ρ : D.Id → ℝ) :=
  Trails.EA (D.spike γ s)-avg ρ (D.dual γ s l ρ)
def support (γ s : ℝ) (i : D.Id) := (D.plane γ s i,
  Trails.EA (D.spike γ s)+⟪D.plane γ s i,D.spike γ s⟫-s^2*D.slow i)

structure Run (γ s l : ℝ) (ρ : D.Id → ℝ) : Prop where
  input : 0≤l
  prob : Prob ρ
  test : ∀ i,avg ρ (D.dual γ s l ρ)≤D.dual γ s l ρ i

lemma run (γ s : ℝ) (hl : 0≤l) : ∃ ρ,D.Run γ s l ρ := by
  let P := fun i => s^2*D.slow i+⟪D.plane γ s i,l • e₀-D.spike γ s⟫
  obtain ⟨ρ,hρ,ht⟩ := support_exists P (D.plane γ s)
  refine ⟨ρ,hl,hρ,fun i => ?_⟩
  have he : D.dual γ s l ρ=fun j => P j+⟪D.plane γ s j,mix ρ (D.plane γ s)⟫ := by
    ext j
    rw [dual,lift,mixed γ s hρ]
    unfold P
    simp only [inner_add_right,inner_sub_right];ring
  rw [he]
  exact ht i

lemma head_plane (γ s : ℝ) : D.plane γ s D.head=D.spike γ s := by
  simp [plane,split,head,time,weight,alt,pay,rel,push,quad]
lemma last_plane (γ s : ℝ) : D.plane γ s D.last=D.tail γ s := by
  simp [plane,split,D.last_weight,D.last_time,alt,pay,rel,addP,D.zero_pt.1,
    D.zero_pt.2.1,show D.J D.last=0 by rw [J,D.last_label];rfl,push,quad,diff]
lemma head_slow : D.slow D.head=0 := by simp [slow,D.head_weight]
lemma last_slow : D.slow D.last=D.cost := by rw [slow,D.zero_pt.2.2,D.last_weight,one_mul]
lemma head_support (γ s : ℝ) : D.support γ s D.head=Trails.origin (D.spike γ s) := by
  simp only [support,D.head_plane,D.head_slow,mul_zero,sub_zero,Trails.origin]

lemma start_side (γ s : ℝ) :
    ⟪e₃,D.diff γ s⟫=0 := by simp [diff,inner_sub_right,spike,tail]

lemma dot_shift (γ s l : ℝ) (ρ : D.Id → ℝ) :
    ⟪e₃,D.lift γ s l ρ-D.spike γ s⟫=s*D.Rbar ρ := by
  rw [lift,reply]
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,side,D.start_side,
    real_inner_self_eq_norm_sq,norm_e₃,balance,push,e₃_quad]
  ring

lemma dot_push (γ s l : ℝ) (ρ : D.Id → ℝ) (p t : ℝ) :
    ⟪push p t,D.lift γ s l ρ-D.spike γ s⟫=
      D.track s ρ*⟪push p t,D.diff γ s⟫+s^2*⟪push p t,D.balance ρ⟫ := by
  rw [lift,reply,push]
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,quad_e₀,quad_e₃]
  ring

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
