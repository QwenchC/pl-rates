import Papers.ElmFrame
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Chart.Root
variable {Y : Chart} (H : Y.Root)
include H

lemma inv_gt : 0<Y.inv := H.inv_pos H.toMass H.toLeave
lemma rightSide :
    EastLaw Y.x Y.y Y.z Y.k Y.V Y.b Y.o Y.w Y.τ Y.t Y.l Y.β Y.r (1/Y.inv) Y.γ Y.j :=
  ⟨H.east,H.unit,H.x0,H.tap,H.before,H.beta,one_div_pos.mpr H.inv_gt,H.second,H.atom,
    H.level,H.face⟩
lemma ratio : Y.Q=(2*Y.q-Y.a*Y.z^2)/(Y.a+Y.R^2) := by
  have hn := H.inv_gt
  have ha := H.pos
  have hp := (sq_nonneg Y.R).trans_eq H.Rsq
  rw [Chart.Q,H.z2,H.Rsq]
  apply (div_eq_div_iff hn.ne' (by positivity)).mpr
  rw [mul_comm Y.qU,H.value]
lemma sum : 1/Y.inv*Y.g*Y.s/Y.z+1/Y.inv*(Y.γ/Y.z^2+Y.j)=1 := by
  have h := H.inv_gt
  have hz := H.height
  have hc := H.Cpos
  rw [H.z2]
  have he := H.norm
  field_simp at he ⊢
  linarith

omit H in
def fit (H : Y.Root) : Fit where
  a := Y.a
  R := Y.R
  r := Y.r
  x := Y.x
  y := Y.y
  z := Y.z
  k := Y.k
  V := Y.V
  b := Y.b
  o := Y.o
  w := Y.w
  τ := Y.τ
  s := Y.s
  L := Y.L
  t := Y.t
  l := Y.l
  α := Y.α
  β := Y.β
  g := Y.g
  γ := Y.γ
  j := Y.j
  q := Y.q
  Q := Y.Q
  d := Y.d
  ρ := Y.W
  u := 1/Y.inv
  pos := H.pos
  first := H.west H.toLeave
  next := H.rightSide
  steep := H.steep
  last := H.alpha
  before := H.top
  choose := H.first
  clear := by rw [H.Rsq];exact H.active
  mass := H.sum
  merit_eq := by rw [merit,H.sc,← H.ellipse];exact H.match₀
  safe := by rw [H.Rsq];exact H.match₂
  q_eq := by rw [H.rsq];exact H.offer
  d_eq := by rw [offset,H.sc,H.step,Chart.J₀];ring
  d_pos := H.positive
  ratio := H.ratio
  tilt_eq := by rw [Chart.Q,H.tilt];split <;> ring
theorem stationary : H.fit.Stationary := by
  apply Match.stationary
  refine ⟨H.yy,?_,H.xy⟩
  change Y.zz₀+Y.zz₁=Y.a*Y.z^2/(1/Y.inv)
  rw [H.zz,H.z2,one_div,div_inv_eq_mul]
end Chart.Root

end PL01.Family.TwoQuery.Slate
