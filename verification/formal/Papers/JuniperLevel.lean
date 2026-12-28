import Papers.JuniperProduct
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}
namespace Delta.Data.Solved
variable (H : Y.Solved)
include H

lemma cost_rate :
    -Y.cosRate*m₀ Y.w Y.tau Y.t+Y.tauRate*m₁ Y.w Y.tau Y.t+
      Y.o*m₂ Y.w Y.tau Y.t*Y.invRate/2=-(Y.e^2) := by
  rw [H.m0,H.m1,H.m2]
  have he : -Y.cosRate*(Y.e*Y.m0)+Y.tauRate*(Y.e*Y.m1)+Y.o*(Y.e*Y.m2)*Y.invRate/2=
      -Y.e*(Y.m1/Y.B-Y.x*Y.m0/(Y.o*Y.B))+
        Y.e*Y.invRate/2*(Y.x^2/Y.o*Y.m0-2*Y.x*Y.m1+Y.o*Y.m2) := by
    rw [Data.cosRate,Data.tauRate]
    ring
  rw [he,H.m_elo,H.m_energy,Data.invRate,Data.x]
  have hx := H.X
  have hb := H.B
  field_simp
  ring

theorem cost_deriv : HasDerivAt Y.costG (-(Y.e^2)) Y.x := H.cost_rate ▸ H.cost_differential

theorem level : Y.Level := by
  have hd : HasDerivAt (fun u => Y.e*Y.e*(Y.stop-u)) (-(Y.e^2)) Y.x := by
    simpa [sq] using ((hasDerivAt_id' Y.x).const_sub Y.stop).const_mul (Y.e*Y.e)
  have he : HasDerivAt Y.extra 0 (Y.x+0) := by
    simpa only [add_zero,sub_self] using! hd.sub H.cost_deriv
  simpa [Data.Level] using! he.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add Y.x)
end Delta.Data.Solved

theorem Delta.within (hs : s∈Ioc (0:ℝ) Delta.mark) : (Delta.atE Delta.path s).Low :=
  Delta.low hs (Delta.solved hs).level

end PL01.Family.TwoQuery.Slate
