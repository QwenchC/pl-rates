import Papers.RillMinimum
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

lemma vec_units : X^2+Y^2=M^2/2 := by
  have h : X^2=M*(2*a) := by
    calc
      _ = 2*a*(a*X^2) := by linear_combination -2*X^2*Noise.aa
      _ = _ := by rw [ca₂];ring
  rw [h,y₂,M,W]
  ring
namespace Batch
variable (D : Batch) (I J : Tag)

def dir := (1/M) • (D.A-D.B)
def vecP := D.S⁻¹ ◂ D.pert I
def vecQ := D.S⁻¹ ◂ D.dev I
def perp := D.vecP I-D.depth I • D.dir
def radius := st (len (D.perp I))

lemma dir_unit : Near (D.dir ⬝ D.dir) (1/2) := by
  have h := ((const (1/M)).mul ((const (1/M)).mul
    ((D.aa.minus D.ab).sub ((D.ab).sub D.bb))))
  have he : 1/M*(1/M*(X^2-(0-Y^2)))=1/2 := by
    rw [zero_sub,sub_neg_eq_add,vec_units]
    have := mp
    field_simp
  apply (h.reval he).also
  rw [dir,smul_left,smul_right,dot_sub,sub_dot,sub_dot,dot_sym D.A D.B]

lemma dir_len : Lim (len D.dir) := D.dir_unit.lim.from_dot

lemma vecP_len : Near (len (D.vecP I)) (D.lenP I) := by
  have h₀ : 0≤D.lenP I := (D.length_lim I).nn (div_nonneg (len_nn _) D.Spos.le)
  apply Near.of_sq _ (len_nn _) h₀
  apply ((D.length_lim I).pow 2).also
  rw [←dot_sq,vecP,dot_vec,vec_dot,dot_sq]
  ring

lemma vecQ_lim : Lim (len (D.vecQ I)) := by
  apply Lim.from_dot
  rw [vecQ,dot_vec,vec_dot,dot_sq]
  exact (D.qLim I).square.also (by ring)

lemma perp_lim : Lim (len (D.perp I)) := by
  apply (D.vecP_len I).lim.minus_vec
  apply Lim.from_dot
  rw [smul_left,smul_right]
  exact (const _).lim.mul ((const _).lim.mul D.dir_unit.lim)

lemma radius_lim : Near (len (D.perp I)) (D.radius I) := (D.perp_lim I).near
lemma radius_nn : 0≤D.radius I := (D.radius_lim I).nn (len_nn _)

lemma dirP : Near (D.dir ⬝ D.vecP I) (D.depth I/2) := by
  have h := (const (1/M)).mul (D.second_part I)
  have he : 1/M*(W*D.depth I)=D.depth I/2 := by rw [M];have := wp;field_simp
  apply (h.reval he).also
  rw [dir,vecP,smul_left,vec_dot,inv_mul_eq_div]

lemma dirQ : Near (D.dir ⬝ D.vecQ I) 0 := by
  have h := (D.aqLim I).down D.Sn D.Spos
  have k := (D.bqLim I).down D.Sn D.Spos
  apply ((const (1/M)).lim.small' ((h.sub k).reval (sub_zero _))).also
  rw [dir,vecQ,smul_left,vec_dot,dot_sub,←sub_div,inv_mul_eq_div]

lemma orthogonal : Near (D.dir ⬝ D.perp I) 0 := by
  rw [perp,sub_dot,smul_right]
  exact ((D.dirP I).sub ((const _).mul D.dir_unit)).reval (by ring)
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
