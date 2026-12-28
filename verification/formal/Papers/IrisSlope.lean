import Papers.IrisQuotient
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}

namespace Delta.Data
def Level (Y : Data) := HasDerivAt (fun v => Y.extra (Y.x+v)) 0 0
end Delta.Data

namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma around :
    ∀ᶠ v in 𝓝 (0:ℝ), Y.x+v∈Icc (0:ℝ) Y.stop ∧ Y.x+v<Y.lin (Y.x+v) ∧ 0<Y.eta (Y.x+v) := by
  have h : ContinuousAt (fun v => Y.x+v) (0:ℝ) := by fun_prop
  have hb : ContinuousAt (fun v => Y.lin (Y.x+v)) (0:ℝ) := by unfold Data.lin;fun_prop
  filter_upwards [h (Ioo_mem_nhds (by simpa using H.x) (by simpa using H.spread)),
    h.eventually_lt hb (by simpa [Y.lin_eq] using H.xB),
    H.eta_slope.continuousAt.eventually (Ioi_mem_nhds (by simpa using H.eta_pos))] with v h₁ h₂ h₃
  exact ⟨Ioo_subset_Icc_self h₁,h₂,h₃⟩
end Delta.Data.Good
namespace Delta.Data.Small
variable (H : Y.Good) (J : Y.Small)
include H J

lemma paid_deriv (ht : Y.Level) :
    2*Y.eta Y.x*Y.eta1*Y.factor Y.x+Y.eta Y.x^2*Y.rateF=-(Y.e^2) := by
  have hd := (H.eta_slope.pow 2).mul J.at_root
  have hg : (fun v => Y.costG (Y.x+v)) =ᶠ[𝓝 0]
      (fun v => Y.eta (Y.x+v)^2*Y.factor (Y.x+v)) := by
    filter_upwards [H.around] with v hv using H.separate hv.1 hv.2.1 hv.2.2.le
  have hk := hd.congr_of_eventuallyEq hg
  have hi := (((hasDerivAt_id' (0:ℝ)).const_add Y.x).const_sub Y.stop).const_mul (Y.e*Y.e)
  have he := (hi.sub hk).unique (show HasDerivAt (fun v => Y.extra (Y.x+v)) 0 0 from ht)
  norm_num at he
  linarith

lemma scaled (ht : Y.Level) : Y.eta1/Y.eta Y.x∈Icc (-(17/10):ℝ) 0 :=
  Endpoint.scaled H.eta_pos H.eta_init J.high J.init J.rates (J.paid_deriv H ht)

lemma curve (ht : Y.Level) (hv : |v|≤1/6) (hu : Y.x+v∈Icc (0:ℝ) Y.stop) :
    Y.eta2 v≤-(27/50) := by
  have hc : 2*Y.x-Y.cc+v≤0 := by linarith [J.cc,J.start,(abs_le.mp hv).2]
  have ha : Y.eta1≤0 := by
    have he := (J.scaled H ht).2
    rwa [div_le_iff₀ H.eta_pos,zero_mul] at he
  have hb : Y.sqy (Y.x+v)≤18/25 := by
    rw [Y.sqy_eq]
    linarith [H.lin_side hu,J.upper,sq_nonneg (Y.x+v)]
  rw [Data.eta2,div_le_iff₀ (H.sqy_pos _)]
  linarith [mul_nonneg_of_nonpos_of_nonpos ha hc,J.side]
end Delta.Data.Small

end PL01.Family.TwoQuery.Slate
