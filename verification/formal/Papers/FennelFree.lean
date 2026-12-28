import Papers.FennelParameter
import Family.PairSample
import Family.Global
import Papers.EndpointValues
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Search
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {L μ ν : ℝ} {f : E → ℝ} {g : E → E} {I : Set ℝ} {N : ℕ}

open Check
lemma common_root : Family.root G 0=PL01.root 1 0 := by
  have ht : Family.F G 0 (PL01.root 1 0)=0 := by
    rw [Family.F,ite_eq_right (by norm_num [G] : G.m≠0),target,G_n,G_m]
    rw [show (PL01.root 1 0+1/2*0)/(1/2)=2*PL01.root 1 0+0 by ring]
    change PL01.F 1 0 (PL01.root 1 0)/(1/2)=0
    rw [PL01.root_eq zero_lt_one le_rfl,zero_div]
  rcases lt_trichotomy (Family.root G 0) (PL01.root 1 0) with h|h|h
  · exact ((Family.F_right G le_rfl h).ne' ht).elim
  · exact h
  exact ((Family.F_left G le_rfl (PL01.root_pos zero_lt_one le_rfl) h).ne ht).elim

lemma first_break : Family.critical G 0=PL01.critical 1 0 := by
  rw [Family.critical,ite_eq_right (by norm_num [G] : G.m≠0),critK,Family.rho,tau,target,
    common_root,G_n,G_m,PL01.critical,PL01.rho]
  rw [show (PL01.root 1 0+1/2*0)/(1/2)=2*PL01.root 1 0+0 by ring]
  change (1/2*PL01.ratio 1 0 (PL01.root 1 0)*PL01.M (2*PL01.root 1 0+0)/PL01.M 0-1)/(1/2)=_
  ring

lemma last_break : Family.boundary G=PL01.boundary 1 := by
  apply (poly_mono G).injOn (boundary_pos G).le (PL01.boundary_pos zero_lt_one).le
  rw [Family.boundary_eq,quadPoly,show B G=PL01.A 1 by norm_num [B,G,Param.n,PL01.A],
    show G.A=PL01.A 1 by rfl]
  linear_combination (norm:=ring) -PL01.boundary_eq zero_lt_one

theorem five :
    sSup (results 1 (1/2) (-1) (4/3) 5)∈
      Ioo (0.00020278996045953157:ℝ) 0.00020278996045953158 := by
  have hm : Range 1 (1/2) (-1) := by constructor <;> norm_num
  rw [(worst_case hm _ _).csSup_eq,div_one,div_one,mul_one,unrestricted
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hu := PL01.Numeric.example_four_thirds
  exact ⟨(by norm_num : (0.00020278996045953157:ℝ)<0.18256153979902109155^5).trans_le
    (pow_le_pow_left₀ (by norm_num) hu.1.le _),
    (pow_le_pow_left₀ (le_trans (by norm_num) hu.1.le) hu.2.le 5).trans_lt (by norm_num)⟩

end PL01.Family.Search
