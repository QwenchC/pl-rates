import Papers.RillBias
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

def cp₁ := st (D.C ⬝ D.pert I/D.S^2)
def bq := st (D.B ⬝ D.dev I/D.S^2)
def cq := st (D.C ⬝ D.dev I/D.S^2)
def qSq := st (len (D.dev I)/D.S)^2
def product := st (D.vecQ I ⬝ D.perp I)
lemma cp₁_lim : Near (D.C ⬝ D.pert I/D.S^2) (D.cp₁ I) := (D.cpLim I).near
lemma bq_lim : Near (D.B ⬝ D.dev I/D.S^2) (D.bq I) := (D.bqLim I).near
lemma cq_lim : Near (D.C ⬝ D.dev I/D.S^2) (D.cq I) := (D.cqLim I).near
lemma q_sq_lim : Near (D.vecQ I ⬝ D.vecQ I) (D.qSq I) := by
  apply ((D.qLim I).near.pow 2).also
  rw [vecQ,dot_vec,vec_dot,dot_sq]
  ring

lemma prod_lim : Near (D.vecQ I ⬝ D.perp I) (D.product I) :=
  ((D.vecQ_lim I).dot (D.perp_lim I)).near

lemma qp_lim : Near (D.dev I ⬝ D.pert I/D.S^2) (D.product I) := by
  apply ((D.prod_lim I).plus ((const (D.depth I)).lim.small (D.dirQ I))).also
  rw [perp,sub_dot,smul_right,dot_sym D.dir,vecQ,vecP,dot_vec,vec_dot]
  ring

lemma compare_q : D.cq I≤D.bq I+D.ell₂-D.qSq I/2 := by
  apply (D.cq_lim I).le (((D.bq_lim I).add D.l₂_lim.near).sub
    (((D.qLim I).near.pow 2).div two (by norm_num)))
  rw [div_pow,div_right_comm _ (D.S^2),←add_div,←sub_div]
  exact div_le_div_of_nonneg_right (D.tail_bound I) (sq_nonneg _)

lemma reading_orth : D.bq I+D.cp₁ I+D.product I+D.bias I=0 := by
  have h := (D.bq_lim I).add (D.cp₁_lim I) |>.add (D.qp_lim I) |>.add (D.bias_lim I)
  refine (h.plus (D.noise_vanish I)).uniq ?_
  have he := D.zero_read I
  rw [←show D.C+D.dev I=D.normal I by rw [dev,add_sub_cancel],shift] at he
  simp only [dot_add,add_dot,D.cb,dot_sym (D.dev I) D.B] at he
  convert zero using 1
  simp only [add_dot]
  linear_combination 1/D.S^2*he
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
