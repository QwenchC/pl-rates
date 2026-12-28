import Papers.GustCompare
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

def err (N r p : ℝ) := (5*N+4*N^2)*scale r p

lemma err_nn (hn : 0≤N) (hr : 0≤r) (hp : 0≤p) : 0≤err N r p := by
  unfold err scale;positivity

lemma Control.perp (H : Control D N) : ⟪D.C,D.out⟫=0 := by
  rw [Ref.out,inner_add_right,real_inner_smul_right,real_inner_smul_right,H.ca,H.cb]
  ring

lemma Seen.perp (F : Seen D T N) : ⟪D.C+T.Q,D.final T⟫=0 := by
  have he := F.cb
  rw [inner_add_right] at he
  rw [Ref.final,Ref.out,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,F.ca]
  linarith only [congrArg (W*·) he]

lemma Control.near (H : Control D N) : ‖D.C-negGrad D.F D.out‖ ≤ N*D.r := by
  have hn := H.np
  have hr := H.rn
  apply le_of_sq_le_sq _ (by positivity)
  have hh := H.minor.close H.perp
  have e := mul_le_mul_of_nonneg_left H.big hn.le
  linarith only [hh,H.value,mul_le_mul_of_nonneg_right e (sq_nonneg D.r),
    mul_nonneg hn.le (sq_nonneg D.r)]

lemma Control.no (H : Control D N) : ‖negGrad D.F D.out‖≤2*N := by
  have e := norm_sub_le D.C (D.C-negGrad D.F D.out)
  rw [sub_sub_cancel] at e
  linarith only [e,H.normC,H.near,mul_le_of_le_one_right H.np.le H.ru]

lemma Seen.read' (F : Seen D T N) (H : Control D N) : ‖T.b‖≤N*D.r :=
  F.read.trans (mul_le_mul_of_nonneg_left H.rs H.np.le)
variable (H : Control D N) (F : Seen D T N)
include H F

lemma move_norm :
    ‖T.P+T.b‖^2≤‖T.P‖^2+2*N*D.r*‖T.P‖+N^2*D.r^2 := by
  have hh := (norm_add_le T.P T.b).trans (add_le_add le_rfl (F.read' H))
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  exact le_of_eq (by ring)

lemma inner_cost :
    ⟪D.C,T.P⟫-⟪negGrad D.F D.out,T.P+T.b⟫ ≤ N*D.r*‖T.P‖+2*N^2*D.r^2 := by
  have hu := (real_inner_le_norm (D.C-negGrad D.F D.out) T.P).trans
    (mul_le_mul_of_nonneg_right H.near (norm_nonneg _))
  have hv := (real_inner_le_norm (-(negGrad D.F D.out)) T.b)
  rw [norm_neg,inner_neg_left] at hv
  have he := hv.trans (mul_le_mul H.no F.read (norm_nonneg _) (by linarith only [H.np]))
  rw [inner_sub_left] at hu
  rw [inner_add_right]
  linarith only [hu,he]

lemma output_shift :
    D.F.f (D.final T)-D.h+W*⟪D.C,T.P⟫-W^2/2*‖T.P‖^2 ≤ W*err N D.r ‖T.P‖ := by
  have hh := (le_abs_self _).trans (D.F.quadratic D.out (W • (T.P+T.b)))
  rw [real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    show D.F.g D.out= -negGrad D.F D.out by simp [negGrad],inner_neg_left] at hh
  rw [Ref.final,err,scale]
  have hp := norm_nonneg T.P
  have hw := wp
  have hn := H.np
  have hr := H.rn
  have hl : (1:ℝ)≤W := by linarith only [Wl]
  have hA : 0≤N*D.r^2 := by positivity
  have hB : 0≤N^2*D.r*‖T.P‖ := by positivity
  linear_combination hh+H.value+W*inner_cost H F+W^2/2*move_norm H F+
    N*D.r^2*hl+W*(N*D.r*‖T.P‖+N^2*D.r^2/2)*Wu+
    4*W*hA+4*W*hB+W*N^2/2*sq_nonneg D.r+W*N*D.r*hp

lemma c_up : ⟪D.C,T.P⟫≤W/2*‖T.P‖^2+err N D.r ‖T.P‖ := by
  have e := F.extra (D.final T)
  rw [F.perp,sub_zero] at e
  apply le_of_mul_le_mul_left _ wp
  linarith only [e,output_shift H F]

end PL01.Family.Coin.Noise.Growth
