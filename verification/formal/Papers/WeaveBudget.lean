import Papers.ModeRoundResult
import Papers.ModeFlatResult
/-! Signed balance suffices when discharge is confined to the part with nonpositive t. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

namespace Round
variable (B : P.Round A p ℓ β L α ρ c C a b)
include B

theorem backed_result (T : P.RoundTotals A α c a b) (hp : A.M a≤P.K a) (H : ∀ t∈Ioc a b,P.t t*A.D t≤0) :
    Transfer.Upper p ℓ β (1/L) := by
  have h (t : ℝ) (ht : t∈Icc a b) := (B.all t ht).1.outflow_d (B.all t ht).2 (T.all t ht)
  have hf : P.outflow A b≤P.outflow A a :=
    neg_le_neg_iff.mp (from_right (f:=fun x => -P.outflow A x) B.hab
      (h a (left_mem_Icc.mpr B.hab.le)).continuousAt.continuousWithinAt.tendsto.neg
      (fun t ht => ⟨_,(h t (Ioc_subset_Icc_self ht)).neg,neg_nonneg.mpr (H t ht)⟩))
  have hl : 0≤left P A a := by
    apply nonneg_of_mul_nonneg_right _ (B.ap.trans B.al)
    have he : c*left P A a=(c-α)*(P.K a-A.M a) := by
      unfold left
      linear_combination -B.ga T
    rw [he]
    exact mul_nonneg (sub_pos.mpr B.al).le (sub_nonneg.mpr hp)
  simp only [outflow,T.ja,T.ta,B.next,B.last] at hf
  have he := B.total T
  unfold mass tail at he
  have e : 0≤P.cx A b := by
    have hn := mul_nonneg B.ap.le hl
    unfold cx tail
    unfold left at hn
    linarith only [he,B.scale,B.ke,hf,hn]
  exact radial B.hab.le B.zero B.low
    (P:=P) (A:=A) (α:=α) (ρ:=ρ) (c:=c)
    ⟨(B.all a (left_mem_Icc.mpr B.hab.le)).1.pk,B.ap,B.al,B.cp,B.hi,B.lt,
     hp,B.scale,B.init,B.next,B.dx,B.dy,B.start,T.ga,T.ja,T.ta⟩
    ⟨B.lt,B.lp,B.pp,B.pe,B.paid,B.split,B.ke,B.first,B.last,B.xend,
     B.yend,B.total T,B.tilt T hp,e⟩
    (fun t ht => ⟨(B.all t ht).1,(B.all t ht).2,T.all t ht⟩) B.energy

theorem backed (hp : A.M a≤P.K a) (H : ∀ t∈Ioc a b,P.t t*A.D t≤0) (R : P.Regular A a b) :
    Transfer.Upper p ℓ β (1/L) := by
  obtain ⟨u,v,w,hu,hv,hw,h⟩ := R.make B.hab (P.startAtom A c a) (-α*P.startAtom A c a)
  apply (B.replace u v w).backed_result ⟨hu,hv,by rw [← hu] at hw;exact hw,h⟩
  · exact hp
  exact H
end Round

variable {w : ℝ}
namespace Flat
variable (B : P.Flat A p ℓ β L m k σ w C a b)
include B

theorem backed_result (T : P.FlatTotals A a b) (H : ∀ t∈Ioc a b,P.t t*A.D t≤0) :
    Transfer.Upper p ℓ β (1/L) := by
  have he : Tendsto (P.outflow A) (𝓝[>] a) (𝓝 (0-0-k*(-m))) :=
    (T.j.sub T.t).sub B.tilt
  have h : P.outflow A b≤0-0-k*(-m) :=
    neg_le_neg_iff.mp (from_right (f:=fun x => -P.outflow A x) B.hab he.neg (fun t ht =>
      ⟨_,((B.all t ht).1.outflow_d (B.all t ht).2 (T.all t ht)).neg,neg_nonneg.mpr (H t ht)⟩))
  rw [outflow] at h
  have e : 0≤P.lineCharge A β σ b := by
    unfold lineCharge
    linarith only [B.total T,h,B.bal1,B.bal2,B.cost]
  exact line B.hab B.zero B.hl (B.start T) (w:=w) (σ:=σ)
    ⟨B.low,B.hi,B.lp,B.paid,B.sn,B.sp,B.se,B.gap,B.xend,B.yend,B.end1,B.end2,
     B.bal1,B.bal2,B.total T,e,B.rate⟩
    (fun t ht => ⟨(B.all t ht).1,(B.all t ht).2,T.all t ht⟩) B.energy

theorem backed (H : ∀ t∈Ioc a b,P.t t*A.D t≤0) (R : P.Regular A a b) :
    Transfer.Upper p ℓ β (1/L) := by
  obtain ⟨u,v,r,hu,hv,hr,h⟩ := R.make B.hab 0 0
  have ha := h a (left_mem_Icc.mpr B.hab.le)
  apply (B.replace u v r).backed_result _ H
  exact ⟨hu ▸ ha.dg.continuousAt.continuousWithinAt,
    hv ▸ ha.dj.continuousAt.continuousWithinAt,
    hr ▸ ha.dt.continuousAt.continuousWithinAt,fun t ht => h _ (Ioc_subset_Icc_self ht)⟩
end Flat
end Modes
end PL01.Family.PG.Action
