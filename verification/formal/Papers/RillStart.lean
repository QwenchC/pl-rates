import Papers.RillBills
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)
variable (I : Tag)

lemma start_dot (g : D.Vector) : D.start I ⬝ g= -D.S*(I.time:ℝ*)*a*D.gen ⬝ g := by
  exact vec_seq (k:=fun n => -D.s n*I.time*a) D.gen g

lemma rotate (g : D.Vector) :
    D.offset I ⬝ g=(1+(a:ℝ*))*D.e ⬝ g-D.S*(I.time:ℝ*)*a*D.gen ⬝ g := by
  rw [offset,dot_add,D.start_dot,smul_left,Hyperreal.coe_add,Hyperreal.coe_one]
  ring

lemma offset_lim : Lim (len (D.offset I)/D.S) := by
  have h₀ : Lim (len (D.start I)/D.S) := by
    apply Lim.of_sq
      (((const I.time).lim.mul (const a).lim).pow 2 |>.mul (D.genLim.pow 2))
    rw [div_pow,←dot_sq,D.start_dot,dot_sym D.gen,D.start_dot,dot_sq]
    exact le_of_eq (by have := D.Spos; field_simp)
  have h₁ : Lim (len ((1+a) • D.e)/D.S) := by
    apply Lim.of_sq (((const (1+a)).lim.pow 2).mul ((D.e_lim.down D.Sn D.Spos).lim.pow 2))
    rw [div_pow,div_pow,←dot_sq,smul_left,smul_right,dot_sq]
    exact le_of_eq (by ring)
  refine (h₁.add h₀).of_nn (div_nonneg (len_nn _) D.Spos.le) ?_
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ D.Spos.le
  exact lift_le (u:=fun i => ‖(D.offset I) i‖)
    (v:=fun i => ‖(1+a) • D.e i‖+‖D.start I i‖) (fun i => norm_add_le _ _)

lemma back_cost : Lim (D.pert I ⬝ D.back I/D.S^2) := by
  have e := (D.mpLim I).add ((D.offset_lim I).pairdiv (D.pLim I)) |>.add (D.pLim I).square
  apply ((const I.t).lim.mul e).also
  rw [D.leg,smul_right,add_dot,add_dot,dot_sym D.mid,dot_sym (D.offset I),dot_sq]
  ring

lemma paid_lim :
    Lim (D.loss I/D.S^2) ∧ Lim (D.bFee I/D.S^2) ∧
    Lim ((I.idx:ℝ*)*D.aFee I/D.S^2) := by
  have h := D.l_lim.sub (D.back_cost I)
  have hi := D.aFee_nn I
  have hf := D.loss_nn I
  have hh := D.bFee_nn I
  have hx := mul_nonneg (Hyperreal.coe_nonneg.mpr I.ordinary) hi
  rw [D.own I,←sub_div] at h
  refine ⟨h.of_nn (div_nonneg hf (sq_nonneg _)) ?_,h.of_nn (div_nonneg hh (sq_nonneg _)) ?_,
    h.of_nn (div_nonneg hx (sq_nonneg _)) ?_⟩ <;>
    apply div_le_div_of_nonneg_right _ (sq_nonneg _) <;> linarith only [hf,hh,hx]

lemma loss_lim : Lim (D.loss I/D.S^2) := (D.paid_lim I).1
lemma b_lim : Lim (D.bFee I/D.S^2) := (D.paid_lim I).2.1
lemma a_lim (hi : 0<I.idx) : Lim (D.aFee I/D.S^2) := by
  have hn : (I.idx:ℝ*)≠0 := (Hyperreal.coe_pos.mpr hi).ne'
  exact (((D.paid_lim I).2.2.near.div (const I.idx) hi.ne').lim).also (by field_simp)
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
