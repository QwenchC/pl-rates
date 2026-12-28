import Papers.RillProducts
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}
namespace Batch
variable (D : Batch) (I J : Tag)

def ell := st (D.ℓ/D.S^2)
def ell₂ := st (D.ℓ₂/D.S^2)
def charge := st (D.loss I/D.S^2)
def fund := st (D.aFee I/D.S^2)
def raw := st (D.mid ⬝ D.pert I/D.S^2)
def principal := D.raw I-st D.sigma*D.depth I/M

lemma ell_nn : 0≤D.ell := D.l_lim.near.nn (div_nonneg D.plain (sq_nonneg _))
lemma ell₂_nn : 0≤D.ell₂ := D.l₂_lim.near.nn (div_nonneg D.extra (sq_nonneg _))
lemma charge_lim : Near (D.loss I/D.S^2) (D.charge I) := (D.loss_lim I).near
lemma charge_nn : 0≤D.charge I := (D.charge_lim I).nn (div_nonneg (D.loss_nn _) (sq_nonneg _))
lemma fund_nn : 0≤D.fund I := ArchimedeanClass.stdPart_nonneg (div_nonneg (D.aFee_nn _) (sq_nonneg _))
lemma raw_lim : Near (D.mid ⬝ D.pert I/D.S^2) (D.raw I) := (D.mpLim I).near

lemma prior_zero :
    Near (D.e ⬝ D.pert I/D.S^2) 0 := by
  apply tiny _ (D.e_lim.small (D.pTiny I))
  rw [abs_div,abs_of_nonneg (sq_nonneg D.S),←mul_div_assoc,mul_comm (len (D.pert I)) (len D.e)]
  exact div_le_div_of_nonneg_right (dot_le _ _) (sq_nonneg _)

lemma prior_first :
    Near ((a:ℝ*)*(D.gen ⬝ D.pert I)/D.S) (D.depth I) := by
  apply ((D.depth_lim I).plus ((const a).lim.small ((D.prior_zero I).lim.down D.Sn D.Spos))).also
  rw [axis,D.gen_eq,dot_add]
  ring

lemma start_lim : Near (D.offset J ⬝ D.pert I/D.S^2) (-(J.time*D.depth I)) := by
  have h := ((const (1+a)).lim.small (D.prior_zero I)).sub ((const J.time).mul (D.prior_first I))
  rw [zero_sub] at h
  apply h.also
  rw [D.rotate,Hyperreal.coe_add,Hyperreal.coe_one]
  have := D.Spos
  field_simp

lemma P_cost : Near (D.pert I ⬝ D.back J/D.S^2)
    (J.t*(D.raw I-J.time*D.depth I+(D.transverse I J+D.depth I*D.depth J/2))) := by
  have h := (const J.t).mul (((D.raw_lim I).add (D.start_lim I J)).add (D.products I J))
  rw [←sub_eq_add_neg] at h
  apply h.also
  rw [D.leg,smul_right,add_dot,add_dot,dot_sym D.mid,dot_sym (D.offset J)]
  ring

lemma ordinary_price (hx : 0<x) :
    Near (D.pert I ⬝ D.back (Micro.plain x)/D.S^2)
      ((1+x)⁻¹*(D.principal I+D.transverse I (Micro.plain x))) := by
  apply (D.P_cost I _).reval
  rw [Tag.t_p hx.le,Tag.time_p,D.ordinary hx,principal,M]
  have := wp
  field_simp
  ring

lemma own_price (hx : 0<x) :
    Near (D.pert (Micro.plain x) ⬝ D.back (Micro.plain x)/D.S^2)
      ((1+x)⁻¹*(D.principal (Micro.plain x)+D.radius (Micro.plain x)^2)) := by
  simpa only [D.transverse_self] using D.ordinary_price (Micro.plain x) hx
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
