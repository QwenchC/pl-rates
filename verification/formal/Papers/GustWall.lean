import Papers.GustPlane
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C D P Q U Y Z T R G H f o i j : E}

def gap (F : Smooth E) (h : ℝ) (C i : E) :=
  credit F i-h+⟪C,tip F i⟫-‖C‖^2/2

lemma Minor.test {v : E} (hc : Minor F h C) (hv : ∀ y, s≤fee F i y+⟪negGrad F y,v⟫) :
    s≤gap F h C i+⟪C,v⟫ := by
  let y := tip F i+v-C
  have hh := hv y
  have hu := hc y
  have hy : i+negGrad F i-(y+negGrad F y)=C-v-negGrad F y := by unfold y tip;abel
  rw [fee,hy,show credit F y=F.f y-⟪negGrad F y,negGrad F y⟫/2 from rfl,inner_sub_right,inner_sub_right] at hh
  rw [gap]
  have he : ⟪C,y⟫=⟪C,tip F i⟫+⟪C,v⟫-‖C‖^2 := by
    rw [show y=tip F i+v-C by rfl,inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq]
  rw [real_inner_self_eq_norm_sq] at hh
  have hn := sq_nonneg ‖negGrad F y-C‖
  rw [norm_sub_sq_real] at hn
  linarith only [he,hh,hu,hn]

lemma Minor.gap_nn (hc : Minor F h C) (i : E) : 0≤gap F h C i := by
  have he := hc (tip F i-C)
  have hh := upper_quad F i (tip F i-C)
  rw [show i-F.g i=tip F i by simp [tip,negGrad,sub_eq_add_neg],
    sub_right_comm,sub_self,zero_sub,norm_neg] at hh
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at he
  have hv : ‖F.g i‖=‖negGrad F i‖ := (norm_neg _).symm
  rw [hv] at hh
  rw [gap,credit,real_inner_self_eq_norm_sq]
  linarith only [he,hh]

lemma gap_eq (F : Smooth E) (h : ℝ) (C i : E) :
    gap F h C i=F.f i-h+⟪C,i⟫-‖C-negGrad F i‖^2/2 := by
  rw [gap,credit,real_inner_self_eq_norm_sq,tip,inner_add_right,norm_sub_sq_real]
  ring

lemma Minor.close (hc : Minor F h C) (hi : ⟪C,i⟫=0) :
    ‖C-negGrad F i‖^2≤2*(F.f i-h) := by
  have hh := hc.gap_nn i
  rw [gap_eq,hi] at hh
  linarith only [hh]

lemma change_gap (F : Smooth E) (h : ℝ) (C Q i : E) :
    gap F h (C+Q) i=gap F h C i + ⟪Q,tip F i-C⟫-‖Q‖^2/2 := by
  rw [gap,gap,norm_add_sq_real,inner_add_left,inner_sub_right,real_inner_comm Q C]
  ring

end PL01.Family.Coin.Noise.Growth
