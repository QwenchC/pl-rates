import Papers.IrisPeak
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
def rateF (Y : Data) := deriv Y.fp 0*6
def majorant (Y : Data) (v : ℝ) := Y.factor Y.x+Y.rateF*v+(1/16)*v^2

namespace Small
variable (H : Y.Small)
include H

lemma rates : 1/72<Y.rateF ∧ Y.rateF<1/60 := by
  unfold rateF
  constructor <;> linarith [H.lo,H.hi]

lemma at_root : HasDerivAt (fun v => Y.factor (Y.x+v)) Y.rateF 0 := by
  have h : HasDerivAt Y.fp (deriv Y.fp 0) (6*0) := by simpa using H.diff.hasDerivAt
  have hd : HasDerivAt (fun v : ℝ => 6*v) 6 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul (6:ℝ)
  have he : (fun v => Y.factor (Y.x+v))=Y.fp ∘ (fun v : ℝ => 6*v) := by
    ext v; simp only [Function.comp_apply,fp];ring_nf
  rw [he]
  exact h.comp 0 hd

lemma hull_slope : deriv Y.hullP 0=0-deriv Y.fp 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).mul_const (1/6:ℝ)
  have hh := ((h.mul h).mul_const (1/16:ℝ)).sub H.diff.hasDerivAt
  simpa only [zero_mul,mul_zero,add_zero] using! hh.deriv

lemma enclose (hv : |v|≤1/6) : 1/160<Y.factor (Y.x+v) ∧ Y.factor (Y.x+v)≤Y.majorant v := by
  have ht : |6*v|≤1 := by rw [abs_mul]; norm_num; linarith
  have hh := H.cap (6*v) ht
  have h₀ := H.base (6*v) ht
  rw [H.hull_slope,hullP,hullP,fp,fp,show 6*v*(1/6)=v by ring] at hh
  rw [fp,show 6*v*(1/6)=v by ring] at h₀
  rw [zero_mul,add_zero] at hh
  refine ⟨h₀,?_⟩
  unfold majorant rateF
  linarith

lemma increase (hv : |v|≤1/6) : 0≤Y.rateF+(1/16)*v := by
  linarith [H.rates.1,(abs_le.mp hv).1]
end Small
end Delta.Data

end PL01.Family.TwoQuery.Slate
