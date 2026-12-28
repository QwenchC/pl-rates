import Papers.FlaxCap
import Papers.FlaxRadius
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}
namespace Delta.Data
variable (Y : Data)

def row : Chart where
  a := Y.e^2
  x := Y.x
  y := Y.y
  b := Y.b
  z := Y.z
  k := Y.k
  o := Y.o
  w := Y.w
  α := Y.α
  β := Y.β
  t := Y.t
  r2 := Y.r2
  R2 := Y.R2
  S := Y.S
  γ := Y.γ
  d := Y.d
  j := Y.j
  inv := Y.inv
  B := Y.B
  C := Y.C
  W := Y.W
  τ := Y.tau
  s := Y.Kr
  L := Y.α
  l := Y.β
  g := 0
  q := Y.r2/2
  qU := 1-Y.x
structure Solved : Prop extends Y.Good where
  small_A : |Y.e*Y.z0|<1
  small_K : |Y.e*Y.zK|<1
  small_U : |Y.e*Y.zU|<1
end Delta.Data
lemma Delta.solved (hs : s∈Ioc (0:ℝ) mark) : (atE path s).Solved := by
  have H := regular (domain (Ioc_subset_Icc_self hs))
  exact ⟨good hs,H.small_A,H.small_K,H.small_U⟩
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma frame : Y.row.Frame :=
  ⟨sq_pos_of_pos H.pos,H.x,H.xB,H.B1,H.y,H.b,H.z,H.b2,H.z2,by
    change Y.B=Y.x^2+Y.y^2;rw [H.y2];ring,H.cent,rfl,H.ang,H.w,
    Real.sqrt_pos.mpr (one_div_pos.mpr (add_pos one_pos (mul_pos H.k H.k))),
    Y.W_inv,H.winv,H.t,H.before,H.beta,H.alpha,H.beta,H.beta_sq,le_rfl,H.r_alt,
    H.a_back,Y.R_eq⟩
lemma leave : Y.row.Leave := ⟨H.kr.le,H.cap_upper,H.kr_len,le_rfl⟩
lemma osq : Y.o^2=1-Y.x^2/Y.B := by
  rw [Data.o,div_pow,H.y2,H.b2,sub_div,div_self H.B.ne']
lemma atom_eq : Y.j=Y.o^2-Y.γ*Y.β*Y.β := by
  rw [Data.j,Data.γ]
  rw [mul_assoc _ Y.β,← sq Y.β,H.beta_sq]
  ring
lemma inv_eq : Y.inv=Y.γ/Y.C+Y.j := by
  have ho := H.o
  have hx : Y.tau*Y.o=1-Y.x/Y.B := by linarith [H.ang]
  rw [Data.inv,Data.j,Data.γ,← sq Y.o,H.osq]
  have ht := H.t
  calc
    _ = 1-Y.x+Y.x*Y.o*(Y.tau-Y.t) := by rw [slide (Y:=Y)];ring
    _ = _ := by
      rw [show Y.x*Y.o*(Y.tau-Y.t)=Y.x*(Y.tau*Y.o)-Y.x*Y.o*Y.t by ring,hx]
      have hc := H.C
      have hb := H.B
      field_simp
      ring
lemma mass : Y.row.Mass := by
  refine ⟨.inl ⟨rfl,rfl⟩,rfl,H.atom,H.atom_eq,.inr rfl,?_,by simp [Data.row]⟩
  change Y.inv=0*Y.Kr/Y.z+Y.γ/Y.C+Y.j
  rw [zero_mul,zero_div,zero_add,H.inv_eq]
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate
