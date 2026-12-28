import Papers.ModeSigns
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

structure LineStart (P : Modes) (A : Ledger) (ℓ β m k a : ℝ) : Prop where
  low : ℓ<β
  hi : β<1
  mp : 0 < m
  pos : ∀ᶠ t in 𝓝[>] a,0<P.K t ∧ 0<P.s t ∧ P.t t<P.s t ∧ 0≤A.M t
  st : Tendsto P.s (𝓝[>] a) (𝓝 0)
  tt : Tendsto P.t (𝓝[>] a) (𝓝 0)
  tx : Tendsto P.x (𝓝[>] a) (𝓝 (-(1-β)))
  ty : Tendsto P.y (𝓝[>] a) (𝓝 (β-ℓ))
  ratio : Tendsto (fun t => P.t t/P.s t) (𝓝[>] a) (𝓝 (-m))
  mass : Tendsto (fun t => P.K t*P.s t) (𝓝[>] a) (𝓝 k)
  price : Tendsto (fun t => A.M t*P.s t) (𝓝[>] a) (𝓝 k)
  i : Tendsto P.I (𝓝[>] a) (𝓝 0)
  g : Tendsto A.R (𝓝[>] a) (𝓝 0)
  j : Tendsto A.W (𝓝[>] a) (𝓝 0)
  t : Tendsto A.T (𝓝[>] a) (𝓝 0)

namespace LineStart
variable (H : P.LineStart A ℓ β m k a)
include H
lemma adj : Tendsto (fun t => P.adj A ℓ 1 t*P.s t^2) (𝓝[>] a) (𝓝 0) := by
  have he : 1- -m ≠ 0 := by linarith only [H.mp]
  have q := (((H.mass.mul H.tx).sub (H.mass.mul H.ty)).add
    ((H.price.const_mul (1-ℓ)).mul (tendsto_const_nhds (x:=(1:ℝ)) |>.sub H.tt))).div
    ((tendsto_const_nhds (x:=(1:ℝ))).sub H.ratio) he
  rw [show k* -(1-β)-k*(β-ℓ)+(1-ℓ)*k*(1-0)=0 by ring,zero_div] at q
  apply q.congr'
  filter_upwards [H.pos] with t h
  have hn := h.2.1.ne'
  have hp := (sub_pos.mpr h.2.2.1).ne'
  simp only [Pi.div_apply,Modes.adj,fee,X,Y,one_mul,mul_one]
  rw [show 1-P.t t/P.s t=(P.s t-P.t t)/P.s t by field_simp]
  field_simp

lemma first : Tendsto (fun t => P.first A ℓ 1 t*P.s t) (𝓝[>] a) (𝓝 (k*(1-β))) := by
  have q := H.adj.sub (H.mass.mul H.tx)
  rw [show 0-k* -(1-β)=k*(1-β) by ring] at q
  apply q.congr'
  filter_upwards [H.pos] with t h
  have e := At.identity (show 1*P.t t<P.s t by rw [one_mul];exact h.2.2.1) A ℓ
  rw [X] at e
  linear_combination P.s t*e
lemma second : Tendsto (fun t => P.second A ℓ 1 t*P.s t) (𝓝[>] a) (𝓝 (-k*(β-ℓ))) := by
  have q := H.first.sub (H.price.const_mul (1-ℓ))
  rw [show k*(1-β)-(1-ℓ)*k= -k*(β-ℓ) by ring] at q
  exact q.congr (fun t => by simp only [Modes.first,fee];ring)
lemma init : Line.Initial ℓ β a m k (P.state A ℓ 1) P.K := by
  constructor <;> simp only [state,div_one]
  · filter_upwards [H.pos] with t h
    exact ⟨h.1,h.2.1,mul_nonneg (sub_nonneg.mpr (H.low.trans H.hi).le) h.2.2.2⟩
  all_goals first | exact H.st | exact H.mass | exact H.ratio | exact H.first | exact H.second | exact H.adj | exact H.i | exact H.g | exact H.j | exact H.t
end LineStart
end Modes
end PL01.Family.PG.Action
