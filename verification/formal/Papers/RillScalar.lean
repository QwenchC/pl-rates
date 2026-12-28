import Papers.RillDrop
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def depth (I : Tag) := st (D.axis I)
def pressure (r : ℝ) := st (D.E r)
def forceAt (r : ℝ) := (a:ℝ*)*D.gen ⬝ D.pert (bend r)/D.S

lemma u_near (r : ℝ) : Near (D.forceAt r) (D.depth (bend r)) := by
  have h₃ := D.pLim (bend r)
  have hv : Near (D.e ⬝ D.pert (bend r)/D.S) 0 := by
    apply tiny _ (h₃.small D.eTiny)
    rw [abs_div,abs_of_pos D.Spos,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (dot_le _ _) D.Spos.le
  apply ((D.axis_lim _).near.plus ((const a).lim.small hv)).also
  rw [forceAt,D.gen_eq,dot_add,axis]
  ring

lemma Cscale (r : ℝ) :
    Near (D.cFee (bend r)/D.S) (st D.tilt+D.depth (bend r)) := by
  have ha := (D.cpLim (bend r)).down D.Sn D.Spos
  have hb := (D.mpLim (bend r)).down D.Sn D.Spos
  have hc := D.l₂_lim.down D.Sn D.Spos
  have hd := ((D.b_lim (bend r)).down D.Sn D.Spos)
  have he := (D.middle.divdot D.e_lim (sq_nonneg _)).down D.Sn D.Spos
  have hg := (one.plus ((const r).lim.small D.Sn))
  have hf := hg.mul (D.finite_tilt.near.plus ((const a).lim.small he))
  rw [one_mul] at hf
  apply (((((hf.add (D.axis_lim (bend r)).near).plus ha).minus hb).plus hc).plus hd).also
  rw [D.c_exact,dot_sub,D.gen_eq,add_dot,tilt,axis]
  ring

lemma bend_comparison (r t : ℝ) :
    D.E t+(r-t:ℝ)*D.forceAt t+
      len (D.pert (bend r)-D.pert (bend t))^2/D.S^2/2 ≤ D.E r := by
  let X := D.site (bend r)
  let Y := D.site (bend t)
  have h₁ : D.spot X-D.spot Y=D.pert (bend r)-D.pert (bend t)+
      (D.start (bend r)-D.start (bend t)) := by
    rw [←sub_sub_sub_cancel_right (D.spot X) (D.spot Y) (D.spot D.xb)]
    unfold X Y
    rw [D.bend_back,D.bend_back]
    abel
  have h₂ := D.fee_change X D.xb Y
  rw [h₁,D.slope_b,D.at_tag,D.bend_grad] at h₂
  rw [show D.B-(D.B+D.pert (bend t))=(0:D.Vector)-D.pert (bend t) by abel,dot_sub,
    show (0:D.Vector) ⬝ (D.pert (bend r)-D.pert (bend t)+(D.start (bend r)-D.start (bend t)))=0 from
      lift_eq (u:=fun i => ⟪(0:D.Space i),_⟫) (v:=fun _ => 0) (fun _ => inner_zero_left _),
    add_dot,sub_dot,sub_dot,dot_sym _ (D.start (bend r)),dot_sym _ (D.start (bend t)),D.start_dot,
    D.start_dot,Tag.time_b,Tag.time_b,dot_sq,dot_sym (D.pert (bend t))] at h₂
  dsimp only [X,Y] at h₂
  rw [E,E,bFee,bFee,forceAt,norm_sub,Hyperreal.coe_sub]
  have := D.Spos
  field_simp
  linarith only [h₂,D.fee_nn (D.site (bend r)) (D.site (bend t))]
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
