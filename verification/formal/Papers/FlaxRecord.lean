import Papers.FlaxBack
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

lemma chart_eq {X Y : Chart}
    (ha : X.a=Y.a)
    (hx : X.x=Y.x)
    (hB : X.B=Y.B)
    (hC : X.C=Y.C)
    (hy : X.y=Y.y)
    (hb : X.b=Y.b)
    (hz : X.z=Y.z)
    (hk : X.k=Y.k)
    (ho : X.o=Y.o)
    (hτ : X.τ=Y.τ)
    (hW : X.W=Y.W)
    (hw : X.w=Y.w)
    (hs : X.s=Y.s)
    (ht : X.t=Y.t)
    (hL : X.L=Y.L)
    (hl : X.l=Y.l)
    (hα : X.α=Y.α)
    (hβ : X.β=Y.β)
    (hr2 : X.r2=Y.r2)
    (hR2 : X.R2=Y.R2)
    (hS : X.S=Y.S)
    (hγ : X.γ=Y.γ)
    (hg : X.g=Y.g)
    (hj : X.j=Y.j)
    (hinv : X.inv=Y.inv)
    (hd : X.d=Y.d)
    (hq : X.q=Y.q)
    (hqU : X.qU=Y.qU) : X=Y := by
  cases X
  cases Y
  rw [Chart.mk.injEq]
  exact ⟨ha,hx,hB,hC,hy,hb,hz,hk,ho,hτ,hW,hw,hs,ht,hL,hl,hα,hβ,hr2,hR2,hS,hγ,hg,hj,hinv,hd,hq,hqU⟩

namespace Echo
variable {Q : Chart} {Z : Alpha.Data} (H : Echo Q Z)
include H

lemma recast {off : Bool} (hs : (Z.row off).s=Q.s) (hL : (Z.row off).L=Q.L)
    (hg : Z.g off=Q.g) (hq : Z.qU off=Q.qU) :
    Z.row off=Q := by
  have hi : Z.inv off=Q.inv := by
    have h : Z.g off*Z.s=Z.g off*(Z.row off).s := by
      cases off
      · rfl
      · simp [Alpha.Data.g]
    rw [Alpha.Data.inv,h,hs,H.z,H.gamma,H.C,hg,H.good.norm,H.gone,add_zero]
  exact chart_eq H.a H.x H.B H.C H.y H.b H.z H.k H.o H.tau H.W H.w hs H.t
    hL H.l H.alpha H.beta H.r2 H.R2 H.S H.gamma hg H.gone.symm hi H.d H.q hq
lemma short (hg : Q.g=0) (hl : Q.L=Q.α) : Z.row true=Q := by
  have hk : Z.κ=Q.s := by
    rw [Alpha.Data.κ,H.alpha,H.k,← hl,H.good.length,add_sub_cancel_left,Real.sqrt_sq H.good.head]
  apply H.recast (off:=true) hk (H.alpha.trans hl.symm) hg.symm
  rw [Alpha.Data.qU,H.x,H.good.tilt,ite_eq_left hg];rfl
lemma long (hs : Z.s=Q.s) (hg : Q.g≠0) : Z.row false=Q := by
  have hl : Z.L=Q.L := by
    rw [Alpha.Data.L,H.k,hs,← sq,← sq,← H.good.length,
      Real.sqrt_sq (H.good.alpha.le.trans H.good.long)]
  have he := H.good.first.resolve_left (fun hu => hg hu.1)
  apply H.recast (off:=false) hs hl
  · change Z.y/Z.k=Q.g
    rw [H.y,H.k,← he]
  change Z.y/Z.k*Z.L*Z.alpha=_
  rw [H.y,H.k,hl,H.alpha,H.good.tilt,ite_eq_right hg,← he]
end Echo

end PL01.Family.TwoQuery.Slate
