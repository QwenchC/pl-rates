import Papers.GustLedger
import Papers.GustGrowth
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

structure Base (D : Ref E) : Prop where
  radius : D.r∈Ioc (0:ℝ) (1/1000000)
  δp : 0<D.δ
  τp : 0<D.τ
  δτ : D.δ*D.τ≤D.r^2
  ratio : D.δ≤D.τ*D.r
  model : Model (D.δ^2) D.F
  unit : D.δ^2*D.F.f 0=1
  ref : D.F.f 0-D.h≤K
  minor : Minor D.F D.h D.C
  ca : ⟪D.C,D.gen⟫=0
  cb : ⟪D.C,D.readB⟫=0
  readA : ‖D.e‖≤D.r^2*‖D.A‖
  readB : ‖D.f‖≤D.r^2*‖D.B‖

structure Perturbed (D : Ref E) (t : ℝ) (f : E) : Prop where
  pos : 0≤ t
  cap : t≤2
  read : ‖f‖≤D.r^2*‖D.slopeB t‖
  level : D.h≤D.F.f (D.exit t f)

omit [CompleteSpace E] in
lemma inner_abs (ha : ‖A‖≤x) (hb : ‖B‖≤y) : |⟪A,B⟫|≤x*y :=
  (abs_real_inner_le_norm A B).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

lemma grow_at (F : Smooth E) (x : E) : ‖negGrad F x‖≤‖negGrad F 0‖+‖x‖ := by
  have h := neg_lip F x 0
  rw [sub_zero] at h
  have e := norm_add_le (negGrad F x-negGrad F 0) (negGrad F 0)
  rw [sub_add_cancel] at e
  linarith only [h,e]

lemma fee_cap (F : Smooth E) (x y : E) : fee F x y≤‖x-y‖^2/2 := by
  have h := (le_abs_self _).trans (F.quadratic y (x-y))
  rw [add_sub_cancel] at h
  have h' := fee_eq F y x
  rw [rem,show negGrad F y= -F.g y from rfl,inner_neg_left] at h'
  linarith only [h,h',sq_nonneg ‖negGrad F x- -F.g y‖]

namespace Base
variable (H : Base D)
include H

lemma rp : 0<D.r := H.radius.1
lemma ru : D.r≤1 := by linarith only [H.radius.2]
lemma rs : D.r^2≤D.r := by nlinarith only [H.rp,H.ru]
lemma rs1 : D.r^2≤1 := H.rs.trans H.ru
lemma small : D.r^2≤1/2 := H.rs.trans (by linarith only [H.radius.2])
lemma fees (x y : E) : 0≤fee D.F x y := H.model.fees (sq_pos_of_pos H.δp) x y

lemma out_orth : ⟪D.C,D.out⟫=0 := by
  rw [Ref.out,inner_add_right,real_inner_smul_right,real_inner_smul_right,H.ca,H.cb]
  ring

lemma first : ‖D.A‖≤8 := by
  have hf := H.minor D.gen
  rw [H.ca,sub_zero] at hf
  have he := upper_quad D.F 0 D.gen
  rw [show (0:E)-D.F.g 0=D.A by rw [zero_sub];rfl,
    show D.gen-D.A=D.e by rw [Ref.gen,add_sub_cancel_left],
    show ‖D.F.g 0‖=‖D.A‖ from (norm_neg _).symm] at he
  have ht := H.readA.trans (mul_le_mul_of_nonneg_right H.small (norm_nonneg D.A))
  nlinarith only [hf,he,pow_le_pow_left₀ (norm_nonneg _) ht 2,H.ref,Ku]

lemma ea : ‖D.e‖≤8*D.r^2 := by
  rw [mul_comm]
  exact H.readA.trans (mul_le_mul_of_nonneg_left H.first (sq_nonneg _))

lemma gen_norm : ‖D.gen‖≤16 := by
  rw [Ref.gen]
  linarith only [H.first,H.ea,H.rs1,norm_add_le D.A D.e]

lemma yn : ‖D.y‖≤32 := by
  rw [Ref.y,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [ap] : 0<1+a)]
  linarith only [H.gen_norm,mul_le_mul_of_nonneg_right au.le (norm_nonneg D.gen)]

lemma gy : ‖negGrad D.F D.y‖≤40 := by
  have hh : ‖negGrad D.F D.y‖ ≤ ‖D.A‖+‖D.y‖ := grow_at D.F D.y
  linarith only [H.first,H.yn,hh]

lemma ty : ‖tip D.F D.y‖≤72 := by
  rw [tip]
  linarith only [norm_add_le D.y (negGrad D.F D.y),H.gy,H.yn]

lemma gc : ‖D.C‖≤14 := by
  have he := H.minor.close (i:=0) (inner_zero_right _)
  have hp : ‖D.C-negGrad D.F 0‖≤6 := by nlinarith only [he,H.ref,Ku]
  change ‖D.C-D.A‖≤6 at hp
  have h := norm_add_le (D.C-D.A) D.A
  rw [sub_add_cancel] at h
  linarith only [h,hp,H.first]

end Base

end PL01.Family.Coin.Noise.Growth
