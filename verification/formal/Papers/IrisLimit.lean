import Papers.IrisSlope
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}

namespace Delta.Data.Small
variable (H : Y.Solved) (J : Y.Small)
include H J

theorem limit (ht : Y.Level) (hv : |v|≤1/6) (hu : Y.x+v∈Icc (0:ℝ) Y.stop)
    (hb : Y.x+v<Y.lin (Y.x+v)) (he : 0≤Y.eta (Y.x+v)) :
    0≤Y.extra (Y.x+v) := by
  have hK := H.eta_pos
  have hk : Y.eta Y.x≤3/125 := H.eta_init.trans_le J.loss.le
  have heq := H.eta_expand v
  have hi := H.extra_init
  rw [Data.extra,H.separate (Ioo_subset_Icc_self H.xmem) (by rw [Y.lin_eq];exact H.xB) hK.le] at hi
  have hd := J.paid_deriv H.toGood ht
  obtain ⟨hlo,hhi⟩ := J.enclose hv
  have key := Endpoint.second (a:=Y.factor Y.x) (b:=Y.rateF)
    hK hk (J.scaled H.toGood ht) he hv (J.curve H.toGood ht hv hu)
    (by rw [mul_div_cancel₀ _ hK.ne'];exact heq) (rfl : Y.majorant v=_)
    (hlo.le.trans hhi) (J.increase hv)
  have hr : 2*Y.eta Y.x^2*(Y.eta1/Y.eta Y.x)*Y.factor Y.x+Y.eta Y.x^2*Y.rateF=-(Y.e^2) := by
    rw [← hd]
    have h₀ := hK.ne'
    field_simp
  rw [hr] at key
  rw [Data.extra,H.separate hu hb he]
  linarith only [hi,(mul_le_mul_of_nonneg_left hhi (sq_nonneg _)).trans key]
end Delta.Data.Small

end PL01.Family.TwoQuery.Slate
