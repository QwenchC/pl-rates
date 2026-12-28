import Papers.PriceLaw
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

/-- Angular form of (ric) and (tauineq). No comparison principle
or property of the objective appears in this test. -/
structure Ric (B : Seed p ℓ β L) (T : ℝ → ℝ) (c : ℝ) : Prop where
  smooth : ∀ t∈B.arcSet,DifferentiableAt ℝ T t
  low : ∀ t∈B.arcSet,0≤T t
  high : ∀ t∈B.arcSet,t≤T t
  cap : ∀ t∈B.arcSet,t*T t≤1
  ode : ∀ t∈B.arcSet,Ω p ℓ T t=B.U T t*(B.back T c t-B.j T t)
  ps : ∀ t∈B.arcSet,(1-ℓ)*rwgt ℓ t≤B.U T t*(B.back T c t+B.j T t)

lemma room (ht : t∈B.arcSet) (hρ : B.S B.z<1) (hc : B.S B.z<c)
    (hl : 0≤T t) (hu : t≤T t) (he : t*T t≤1) (hd : DifferentiableAt ℝ T t) :
    B.Room T c t := by
  have h := B.t_bound 1 ht
  change t*B.S t/B.v≤B.S B.z at h
  have ha := (div_lt_iff₀ B.vp').mp (h.trans_lt hρ)
  rw [one_mul] at ha
  exact ⟨ht,hl,hu,he,B.s_pos.trans hc,(B.run.s_max ht).trans_lt hc,ha,hd⟩

namespace Ric
variable (H : B.Ric T c) (hr : B.S B.z<1) (hc : B.S B.z<c)
include H hr hc
lemma cell (ht : t∈B.arcSet) : B.Room T c t :=
  room ht hr hc (H.low _ ht) (H.high _ ht) (H.cap _ ht) (H.smooth _ ht)
lemma help_eq (ht : t∈B.arcSet) : B.help T t=B.back T c t := by
  rw [help,H.ode t ht,mul_div_cancel_left₀ _ (H.cell hr hc ht).hu.ne',sub_add_cancel]
lemma out_eq (ht : t∈B.arcSet) : B.out T c t=B.back T c t := by
  have h := H.cell hr hc ht
  rw [out,H.help_eq hr hc ht,div_eq_iff h.cp.ne']
  have e : B.back T c t*(c-B.S t)=T t-t :=
    div_mul_cancel₀ _ (sub_pos.mpr h.sl).ne'
  linear_combination -e
lemma no_drop (t : ℝ) (ht : t∈B.arcSet) : B.drop T c t=0 := by
  rw [drop,H.help_eq hr hc ht,H.out_eq hr hc ht,sub_self]
lemma interior : B.Interior T c := by
  refine ⟨fun _ ht => H.cell hr hc ht,fun t ht => (H.no_drop hr hc t ht).ge,?_,?_⟩
  · intro t ht
    rw [good,H.no_drop hr hc t ht,mul_zero,sub_zero,H.out_eq hr hc ht]
    exact H.ps _ ht
  have e : ContinuousOn (B.back T c) B.arcSet :=
    fun _ ht => (H.cell hr hc ht).bc.continuousWithinAt
  exact e.congr (fun _ ht => H.out_eq hr hc ht)
end Ric
end Seed
end PL01.Family.PG.Transfer
