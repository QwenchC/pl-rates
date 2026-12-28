import Papers.RillDisk
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}
variable {E : ℕ → Type} [∀ n,NormedAddCommGroup (E n)] [∀ n,InnerProductSpace ℝ (E n)]
  {f g l₁ l₂ : ∀ n,E n}

lemma weak (hf : Lim (len f)) (hg : Near (len g) 0) :
    Near (f ⬝ g) 0 := tiny (dot_le _ _) (hf.small' hg)

lemma slight (hf : Near (f ⬝ f) x) (hg : Near (len g) 0) :
    Near ((f+g) ⬝ (f+g)) x := by
  have hh := weak hf.lim.from_dot hg
  have h₂ := weak hg.lim hg
  rw [dot_add,add_dot,add_dot,dot_sym g f]
  apply (hf.plus hh).plus
  exact hh.plus h₂

lemma length_smul (f : ∀ n,E n) (hx : 0≤x) :
    len (x • f)=(x:ℝ*)*len f := by
  apply (sq_eq_sq₀ (len_nn _) (mul_nonneg (Hyperreal.coe_nonneg.mpr hx) (len_nn _))).mp
  rw [←dot_sq,smul_left,smul_right,dot_sq]
  ring


namespace Batch
variable (D : Batch)
variable (I : Tag)

def law (x : ℝ) := a*X*(D.c*Y+x*D.u₂*X-D.c*√(Y^2+x^2*X^2))
def refund := a*X*Y*(D.c-D.u₃)
def bias := st (D.C ⬝ D.noiseAt I/D.S^2)

lemma refund_nn : 0≤D.refund :=
  mul_nonneg (mul_pos (mul_pos ap xp) yp).le (sub_nonneg.mpr D.third_le)
lemma zero_law : D.law 0=0 := by simp [law,sqrt_sq yp.le]

lemma field_lim :
    Near (len (D.grad I)) (I.t*√(Y^2+I.idx^2*X^2)) := by
  have h₁ : Near ((I.idx • D.A+D.B) ⬝ (I.idx • D.A+D.B)) (Y^2+I.idx^2*X^2) := by
    rw [dot_add,add_dot,add_dot,smul_left,smul_right,smul_left,smul_right,dot_sym D.A D.B]
    have he := (const I.idx).lim.small D.ab
    rw [mul_comm] at he
    exact ((((const I.idx).mul ((const I.idx).mul D.aa)).plus he).add (he.add D.bb)).reval (by ring)
  have h₂ : Near (len (I.idx • D.A+D.B+D.pert I)) √(Y^2+I.idx^2*X^2) := by
    apply Near.of_sq _ (len_nn _) (sqrt_nonneg _)
    rw [←dot_sq,sq_sqrt (by positivity)]
    exact slight h₁ (D.pTiny I)
  rw [D.moves,show (1-I.t) • D.A+I.t • (D.B+D.pert I)=
    I.t • (I.idx • D.A+D.B+D.pert I) by rw [I.ratio];module,length_smul _ I.pos.le]
  exact (const I.t).mul h₂

lemma reading_value :
    -D.c*X*√(Y^2+I.idx^2*X^2)≤
      st (D.C ⬝ D.rError I/D.S^2)/I.t := by
  have ht := D.last.divdot (D.reLim I) (sq_nonneg _)
  have hh : len (D.rError I)≤D.noise*len (D.grad I) :=
    lift_le (u:=fun i => ‖D.rError I i‖) (v:=fun i => D.ε i*‖D.grad I i‖) (D.error I)
  have he := ht.near.neg.le (D.normC.mul (D.noise_scale.mul (D.field_lim I))) (by
    rw [←neg_div,div_mul_eq_mul_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((neg_le_abs _).trans ((dot_le _ _).trans
      (mul_le_mul_of_nonneg_left hh (len_nn _)))) (sq_nonneg _))
  rw [le_div_iff₀ I.pos]
  linarith only [he]
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
