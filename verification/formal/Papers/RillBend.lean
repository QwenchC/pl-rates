import Papers.RillRates
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def axis (I : Tag) := (a:ℝ*)*D.A ⬝ D.pert I/D.S
def tilt := (a:ℝ*)*D.B ⬝ D.A/D.S
def E (r : ℝ) := D.bFee (bend r)/D.S^2+len (D.pert (bend r))^2/D.S^2/2

lemma axis_lim (I : Tag) : Lim (D.axis I) := by
  rw [axis,mul_div_assoc]
  exact (const a).lim.mul (D.first.divdot (D.pLim I) D.Spos.le)
lemma eLim (r : ℝ) : Lim (D.E r) :=
  (D.b_lim _).add (((D.pLim _).square.near.div two (by norm_num)).lim)
lemma eNonneg (r : ℝ) : 0≤D.E r :=
  add_nonneg (div_nonneg (D.bFee_nn _) (sq_nonneg _))
    (div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) zero_le_two)
lemma origin : D.C ⬝ D.gen=0 := by rw [D.gen_eq,add_dot,D.ca,neg_add_cancel]

lemma bend_grad (r : ℝ) : D.grad (bend r)=D.B+D.pert (bend r) := by
  rw [D.moves,Tag.bend_t,sub_self,zero_smul,zero_add,one_smul]

lemma bend_site (r : ℝ) : D.site (bend r)=D.ya+D.start (bend r) := by
  funext n
  simp only [site,Tag.bend_t,one_smul,ya,Pi.add_apply]

lemma bend_back (r : ℝ) :
    D.spot (D.site (bend r))-D.spot D.xb=D.pert (bend r)+D.start (bend r)-a • D.gen := by
  rw [spot,D.spot_b,D.at_tag,D.bend_grad,D.bend_site,D.xb_eq,D.ya_eq,W]
  module

lemma c_exact (r : ℝ) :
    D.cFee (bend r)=D.bFee (bend r)+D.ℓ₂+
    (D.C-D.mid) ⬝ D.pert (bend r)+(a:ℝ*)*D.A ⬝ D.pert (bend r)+
      (1+D.S*r)*a*D.B ⬝ D.gen := by
  rw [cFee,D.gap_change _ D.xb,D.lr₂,D.slope_b,D.bend_back,
    D.mid_eq,dot_sub,sub_dot,add_dot,smul_right,D.origin,
    sub_dot,add_dot,smul_right,dot_sym D.C (D.start _),dot_sym D.B (D.start _),
    D.start_dot,D.start_dot,Tag.time_b,dot_sym D.gen D.C,D.origin,
    dot_sym D.gen D.B,dot_sub,dot_add,smul_left,bFee]
  ring

lemma tilt_eq : D.tilt=D.cFee (bend 0)/D.S-D.bFee (bend 0)/D.S-D.ℓ₂/D.S-
    D.C ⬝ D.pert (bend 0)/D.S+D.mid ⬝ D.pert (bend 0)/D.S-D.axis (bend 0)-
    (a:ℝ*)*(D.B ⬝ D.e/D.S) := by
  rw [D.c_exact,Hyperreal.coe_zero,D.gen_eq,add_dot,dot_sub,axis,tilt]
  ring

lemma finite_tilt : Lim D.tilt := by
  rw [D.tilt_eq]
  exact (((((D.anchor.c₁.sub D.anchor.b₁).sub
    (D.l₂_lim.down D.Sn D.Spos).lim).sub ((D.cpLim _).down D.Sn D.Spos).lim).add
      ((D.mpLim _).down D.Sn D.Spos).lim).sub (D.axis_lim _)).sub
        ((const a).lim.mul ((D.middle.divdot D.e_lim (sq_nonneg _)).down D.Sn D.Spos).lim)
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
