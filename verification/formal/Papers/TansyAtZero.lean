import Papers.TansyBase
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p s t w x y : ℝ} {F : ℝ → Chart}
namespace Upper.Start
open Data

lemma c0 : Z.c0m0=Z.c := by
  simp [Data.c0m0,c0A,half,e]
  ring
lemma c1 : Z.c1m0=Z.c*Z.B := by
  simp [Data.c1m0,c1A,Data.G,Data.J,half,e]
  ring
lemma c12 : Z.c1m2=Z.c*Z.B^3 := by
  rw [Data.c1m2,c1]
  simp [c1A,Data.G,Data.J,half,e]
  ring
lemma a1 : Z.a1m0=0 := by simp [Data.a1m0,Data.a1A,e]
lemma a11 : Z.a1m1=0 := by simp [Data.a1m1,P1_eq,v_eq]
lemma a01 : Z.a0m1=Z.B^2/2 := by rw [Data.a0m1,P0_eq,e];ring
lemma n_eq : Z.n=0 := by simp [Data.n,e,a1]
lemma P10_eq : Z.P10=0 := by simp [Data.P10,e,n_eq]
lemma P12_eq : Z.P12=Z.c*Z.B := by
  have h := zpos
  rw [Data.P12,c1,L1_eq,e];field_simp;ring
lemma g_eq : Z.g=Z.B^2 := by simp [Data.g,k_eq,y_eq,sq]
lemma qU_eq : Z.qU=Z.B*Z.U := by
  have h := B
  rw [Data.qU,L0_eq,k_eq,y_eq];field_simp
lemma gam_eq : Z.gam=Z.Z/Z.K := by
  have ht := tested.X
  have hb := K
  have hz := zpos
  rw [Data.gam,o_eq,t_eq]
  field_simp
lemma iv_eq : Z.iv=1/(Z.K*Z.Z) := by
  have hb := K
  have hz := zpos
  rw [Data.iv,gam_eq,e]
  field_simp;ring
end Upper.Start

end PL01.Family.TwoQuery.Slate
