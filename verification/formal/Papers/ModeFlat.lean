import Papers.ModePrimitives
import Papers.ModeBalance
import Papers.ModeLineEnd
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

structure Flat (P : Modes) (A : Ledger) (p ℓ β L m k σ w C a b : ℝ) : Prop where
  hab : a<b
  zero : 0≤C
  hl : -1≤ℓ
  low : ℓ<β
  hi : β<1
  lp : 0<L
  mp : 0 < m
  sn : 0≤σ
  paid : 0≤A.M b
  fee : A.M b≤L
  sp : 0<P.s b
  se : P.s b<1
  gap : P.t b<P.s b
  xend : P.X b=L*(1-β)
  yend : P.Y b=L*(β-ℓ)
  end1 : w*(1-P.s b)=L*(1-β)
  end2 : w*(1-P.t b)=L*(β-ℓ)
  bal1 : L=k+σ*(1-β)
  bal2 : L=m*k+σ*(β-ℓ)
  last : P.t b=m*P.s b
  scale : k=L*P.s b
  rate : ∃ r : ℝ,0<r ∧ 0<ℓ+r ∧ w=r+p ∧ P.K b*r=w
  energy : P.K b+p*(P.I b+σ)=L^2
  all : ∀ t∈Ioc a b,P.At p ℓ 1 C t ∧ P.Signs A ℓ 1 t
  st : Tendsto P.s (𝓝[>] a) (𝓝 0)
  tt : Tendsto P.t (𝓝[>] a) (𝓝 0)
  tx : Tendsto P.x (𝓝[>] a) (𝓝 (-(1-β)))
  ty : Tendsto P.y (𝓝[>] a) (𝓝 (β-ℓ))
  ratio : Tendsto (fun t => P.t t/P.s t) (𝓝[>] a) (𝓝 (-m))
  mass : Tendsto (fun t => P.K t*P.s t) (𝓝[>] a) (𝓝 k)
  price : Tendsto (fun t => A.M t*P.s t) (𝓝[>] a) (𝓝 k)
  i : Tendsto P.I (𝓝[>] a) (𝓝 0)
  box : Tendsto P.box (𝓝[>] a) (𝓝 (P.box b))

structure FlatTotals (P : Modes) (A : Ledger) (a b : ℝ) : Prop where
  g : Tendsto A.R (𝓝[>] a) (𝓝 0)
  j : Tendsto A.W (𝓝[>] a) (𝓝 0)
  t : Tendsto A.T (𝓝[>] a) (𝓝 0)
  all : ∀ t∈Ioc a b,P.Totals A t

variable {w : ℝ}
namespace Flat
variable (B : P.Flat A p ℓ β L m k σ w C a b)
variable (T : P.FlatTotals A a b)
include B T

lemma start : P.LineStart A ℓ β m k a := by
  refine ⟨B.low,B.hi,B.mp,?_,B.st,B.tt,B.tx,B.ty,B.ratio,B.mass,B.price,B.i,T.g,T.j,T.t⟩
  have hk : 0<k := B.scale.symm ▸ mul_pos B.lp B.sp
  filter_upwards [Ioc_mem_nhdsGT B.hab,B.price.eventually (lt_mem_nhds hk)] with t ht hm
  have e := (B.all t ht).1
  exact ⟨e.pk,e.pos,by simpa only [one_mul] using e.gap,
    nonneg_of_mul_nonneg_left (le_of_lt hm) e.pos⟩

lemma total : A.R b-A.T b=k-A.M b*P.s b*(1-P.t b) := by
  have h : Tendsto (P.lock A 1) (𝓝[>] a) (𝓝 (1*(0-0)+k*(1-0)-P.box b)) :=
    (((T.g.sub T.t).const_mul 1).add
      (B.price.mul (tendsto_const_nhds (x:=(1:ℝ)) |>.sub B.tt))).sub B.box
  have e := same B.hab h
    (fun t ht => (B.all t ht).1.lock_d (B.all t ht).2 (T.all t ht))
  unfold lock at e
  linarith only [e]
end Flat
end Modes
end PL01.Family.PG.Action
