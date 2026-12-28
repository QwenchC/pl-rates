import Papers.TansySolution
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Upper.Jacobian
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

abbrev Vec := Fin 6 → ℝ
def c := arctan (1:ℝ)
lemma pos : 0<c := Start.cpos

/-- The upper residuals on the slice where the scaled time is zero. -/
def slice (v : Vec) : Vec :=
  ![c-v 1, c*(v 5*v 1-v 1^3/2),
    v 1*v 3-(2*c*v 1-v 2)/v 4,
    c*v 1+c*v 1/v 4-2*v 1^2,
    (c*v 1-v 2)/v 4, v 0*c/(v 4*v 1)-v 1^2/2]

structure Values (Z : Data) : Prop where
  e : Z.e=0
  X : 0<Z.X
  B : 0<Z.B
  Zpos : 0<Z.Z
  K : 0<Z.K

namespace Values
open Data
variable {Z : Data} (h : Values Z)
include h

lemma o_eq : Z.o=1 := by simp [Data.o,h.e]
lemma y_eq : Z.y=Z.B := by rw [Data.y,h.o_eq,mul_one]
lemma k_eq : Z.k=1/Z.B := by simp [Data.k,Data.x,h.e,h.y_eq]
lemma p_eq : Z.p=1 := by simp [Data.p,h.e]
lemma L0_eq : Z.L0=1/Z.B := by
  rw [Data.L0,h.e,h.k_eq]
  simp only [zero_mul,add_zero]
  rw [← sq]
  exact Real.sqrt_sq (one_div_pos.mpr h.B).le
lemma L1_eq : Z.L1=1/Z.Z := by
  rw [Data.L1,h.e]
  simp only [zero_mul,add_zero]
  rw [← sq]
  rw [← one_div_pow,Real.sqrt_sq (one_div_pos.mpr h.Zpos).le]
lemma W0_eq : Z.W0=Z.B := by
  rw [Data.W0,h.e,h.k_eq]
  simp only [zero_mul,zero_add]
  rw [← sq]
  rw [Real.sqrt_sq (one_div_pos.mpr h.B).le,one_div_one_div]
lemma c0 : Z.c0m0=Z.c := by
  simp [Data.c0m0,c0A,half,h.e]
  ring
lemma c1 : Z.c1m0=Z.c*Z.B := by
  simp [Data.c1m0,c1A,Data.G,Data.J,half,h.e]
  ring
lemma g_eq : Z.g=Z.B^2 := by simp [Data.g,h.k_eq,h.y_eq,sq]
lemma gam_eq : Z.gam=Z.Z/Z.K := by
  have ht := h.X
  have hb := h.K
  have hz := h.Zpos
  have hh : Z.T=Z.X*Z.K/Z.Z := by simp [Z.expose_T,Data.namedT,h.e]
  rw [Data.gam,h.o_eq,hh]
  field_simp
lemma iv_eq : Z.iv=1/(Z.K*Z.Z) := by
  have hb := h.K
  have hz := h.Zpos
  rw [Data.iv,h.gam_eq,h.e]
  field_simp;ring
lemma H11_eq : Z.H11=Z.c*Z.B/Z.K := by
  have hb := h.B
  have hz := h.Zpos
  have hk := h.K
  have hh : Z.c1m2=Z.c*Z.B^3 := by
    rw [Data.c1m2,h.c1]
    simp [c1A,Data.G,Data.J,half,h.e]
    ring
  rw [Data.H11,h.gam_eq,hh,h.L1_eq,h.y_eq,h.e]
  simp only [zero_mul,mul_zero,zero_add,add_zero,zero_div]
  field_simp
end Values

end PL01.Family.TwoQuery.Slate.Upper.Jacobian
