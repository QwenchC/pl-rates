import Papers.RillSquare
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable {D : Batch} (F : D.Beam r v)

namespace Beam

def entry (i : ℚ) : Row :=
  let I := Micro.plain (i:ℝ)
  ⟨D.charge I,D.principal I+F.overhead,D.radius I,D.fund I⟩
def plan : Plan :=
  ⟨√D.dist,D.dist^2,D.ell+F.overhead,F.sA,D.u₁,D.u₂,F.entry,D.turn⟩

variable {i j : ℚ}

lemma row_ok (hj : 0<j) : Target D.c D.u₂ F.sA j (F.entry j) := by
  have hv := F.target (Micro.plain (j:ℝ))
  rw [Tag.idx_p (by exact_mod_cast hj.le)] at hv
  exact hv

lemma far_ok (hj : 0<j) : Cross 0 j F.plan.far (F.entry j) := by
  have hp : 0<(j:ℝ) := by exact_mod_cast hj
  simp only [Cross,Plan.far,plan,entry,sub_zero,zero_mul]
  linarith only [D.far_price hp,mul_nonneg hp.le F.overhead_nn]

lemma pair_ok (hi : 0< i) (hj : 0<j) : Cross i j (F.entry i) (F.entry j) := by
  have hp : 0<(i:ℝ) := by exact_mod_cast hi
  have h := D.cross_price (Micro.plain (i:ℝ)) (x:=(j:ℝ)) (by exact_mod_cast hj)
  dsimp only at h
  rw [Tag.idx_p hp.le] at h
  simp only [Cross,entry,Rat.cast_sub]
  linarith only [h]

lemma bend_row (hd : 0<D.dist) (i : ℚ) :
    let T := bend (D.whereAt i)
    let e := D.principal T+F.overhead+β*D.radius T^2
    F.plan.bend i=⟨D.charge T+e,-β*D.radius T^2,D.radius T,0⟩ := by
  simp only [Plan.bend,plan,D.turn_eq hd,Row.mk.injEq,and_true]
  rw [β]
  linarith only [D.bend_price (D.whereAt i)]

lemma floor_ok (i : ℚ) : 0≤(F.plan.bend i).l := by
  by_cases h : 0<D.dist
  · rw [F.bend_row h]
    exact add_nonneg (D.charge_nn _) (by linarith only [F.source (D.whereAt i)])
  simp only [Plan.bend,plan,D.no_turn h,sub_zero,zero_pow (by decide : 2≠0),mul_zero,
    zero_div,add_zero]
  exact add_nonneg D.ell_nn F.overhead_nn

lemma bend_ok (i : ℚ) (hj : 0<j) : Cross 0 j (F.plan.bend i) (F.entry j) := by
  by_cases h : 0<D.dist
  · have hp : 0<(j:ℝ) := by exact_mod_cast hj
    have he := D.cross_price (bend (D.whereAt i)) hp
    dsimp only [Tag.idx_b] at he
    have hh := mul_le_mul_of_nonneg_left (F.source (D.whereAt i)) hp.le
    rw [F.bend_row h]
    simp only [Cross,entry,sub_zero]
    linarith only [he,hh]
  have he : F.plan.bend i=F.plan.far := by simp [Plan.bend,plan,D.no_turn h,Plan.far]
  rw [he]
  exact F.far_ok hj

theorem feasible : Valid D.c F.plan := by
  refine ⟨add_nonneg D.ell_nn F.overhead_nn,F.snA,sqrt_nonneg _,?_,D.disk,?_,
    fun _ hj => F.row_ok hj,fun _ hi _ hj => F.pair_ok hi hj,fun _ hj => F.far_ok hj,
    fun i _ => D.r_nn i,fun _ hi => D.turn_rate hi,fun _ hi => D.turn_tip hi,
    fun _ hi _ hj => D.turn_step hi hj,fun i _ => F.floor_ok i,fun i _ _ hj => F.bend_ok i hj⟩
  · change √D.dist^4≤D.dist^2
    rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_sqrt D.nonneg]
  exact fun _ _ => ⟨D.charge_nn _,D.radius_nn _,D.fund_nn _⟩
end Beam
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
