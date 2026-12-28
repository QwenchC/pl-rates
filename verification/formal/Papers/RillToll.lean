import Papers.RillSafe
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

def first := F.charge D.A (D.aFee (bend r))
def second := F.charge D.B (D.bFee (bend r))
def third := F.charge D.C (D.cFee (bend r))

lemma first_nn : 0≤F.first := F.wall_nn 0
lemma second_nn : 0≤F.second := F.wall_nn D.xb
lemma third_nn : 0≤F.third := F.output_nn D.surface

def spent := (a:ℝ*)*F.first+F.second+a*F.third
def due (D : Batch) (r : ℝ) := ((a:ℝ*)*(D.aFee (bend r)/D.S)+D.bFee (bend r)/D.S+a*(D.cFee (bend r)/D.S))

lemma total :
    F.spent=F.tally+D.rayTax v*due D r-
      (W:ℝ*)*((D.mark r v-M)/D.S^2) := by
  rw [spent,due,tally,first,second,third,charge,charge,charge,show (W:ℝ*)=1+2*(a:ℝ*) by
    rw [W];push_cast;rfl]
  ring

lemma bounded (h : D.Safe r) :
    Lim F.first ∧ Lim F.second ∧ Lim F.third ∧ Lim (len F.drift) := by
  have ht : Lim (due D r) :=
    ((((const a).lim.mul h.a₁).add h.b₁).add ((const a).lim.mul h.c₁))
  have hl := ((D.taxLimit F.pos).lim.mul ht).sub ((const W).lim.mul (D.marked r v).lim)
  have hh := ((const (250000:ℝ)).lim.mul D.rat_lim).add ((const K).lim.mul (D.en_small r).lim)
  push_cast at hh
  have p := balance_bound F.first_nn F.second_nn F.third_nn (sq_nonneg (len F.drift))
    (hh.add (two.lim.mul hl)) (by
      have ha : 0≤(a:ℝ*) := (Hyperreal.coe_pos.mpr ap).le
      have h₁ := mul_nonneg ha F.first_nn
      have h₂ := mul_nonneg ha F.third_nn
      have h₃ := F.total
      rw [spent] at h₃
      linarith only [F.limit,h₃,h₁,h₂,F.second_nn])
  exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.of_sq le_rfl⟩
end Beam
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
