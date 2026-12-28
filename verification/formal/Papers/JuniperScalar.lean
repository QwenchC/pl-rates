import Papers.IrisDirect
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

lemma ob : Y.o*Y.B=Y.y*Y.b := by
  rw [Data.o,← H.b2]
  have h := H.b
  field_simp
lemma oval : Y.o^2*Y.B=Y.y^2 := by
  rw [Data.o,div_pow,H.b2,div_mul_cancel₀ _ H.B.ne']
lemma m_elo : Y.m1/Y.B-Y.x*Y.m0/(Y.o*Y.B)=(Y.d-Y.x)/Y.X := by
  rw [H.ob,eq_div_iff H.X.ne']
  have e := H.eq4
  unfold Data.res4 at e
  linarith
lemma m_energy : Y.x^2/Y.o*Y.m0-2*Y.x*Y.m1+Y.o*Y.m2=2*Y.B^2/Y.X := by
  have e := H.eq3
  unfold Data.res3 at e
  have eq : Y.o^2/Y.B*(Y.x^2/Y.o*Y.m0-2*Y.x*Y.m1+Y.o*Y.m2)=
      Y.o*((Y.y/Y.B)^2*Y.m2-2*Y.o*Y.x/Y.B*Y.m1+Y.x^2/Y.B*Y.m0) := by
    have ho := H.o
    rw [div_pow,← H.oval]
    have hb := H.B
    field_simp
    ring
  have hx := H.X
  have hb := H.B
  have ho := H.o
  apply mul_left_cancel₀ (show Y.o^2/Y.B≠0 by positivity)
  rw [eq,show Y.o^2/Y.B*(2*Y.B^2/Y.X)=2*Y.y^2/Y.X by rw [← H.oval];field_simp]
  rw [eq_div_iff hx.ne']
  linear_combination e
end Delta.Data.Solved

end PL01.Family.TwoQuery.Slate
