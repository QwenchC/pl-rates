import Papers.ModeRound
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

namespace Round
variable (B : P.Round A p ℓ β L α ρ c C a b) (T : P.RoundTotals A α c a b)
include B T

def left (P : Modes) (A : Ledger) (a : ℝ) := P.K a-A.M a-A.R a
lemma shallow (hd : ∀ t∈Ioc a b, A.D t=0) : P.cx A b=α*left P A a := by
  have h (t : ℝ) (ht : t∈Icc a b) := (B.all t ht).1.outflow_d (B.all t ht).2 (T.all t ht)
  have e := same B.hab (h a (left_mem_Icc.mpr B.hab.le)).continuousAt.continuousWithinAt
    (fun t ht => by
      have h1 := h t (Ioc_subset_Icc_self ht)
      rw [hd t ht,mul_zero] at h1
      exact h1)
  simp only [outflow,T.ja,T.ta,B.next,B.last] at e
  have he := B.total T
  unfold mass tail at he
  unfold cx tail left
  linear_combination -e + he+B.scale-B.ke

lemma settled (hd : ∀ t∈Ioc a b, A.D t=0) : left P A a+P.cx A b=L^2 := by
  have h (t : ℝ) (ht : t∈Icc a b) := (B.all t ht).1.weigh_d (B.all t ht).2 (T.all t ht)
  have e := same B.hab (h a (left_mem_Icc.mpr B.hab.le)).continuousAt.continuousWithinAt
    (fun t ht => by
      have h1 := h t (Ioc_subset_Icc_self ht)
      rw [hd t ht] at h1
      exact h1)
  simp only [weigh,T.ja,B.start] at e
  unfold left cx tail
  linear_combination -e+B.energy

lemma lowSigns (hd : ∀ t∈Ioc a b, A.D t=0) : A.M a≤P.K a ∧ 0≤P.cx A b := by
  have he := B.settled T hd
  rw [B.shallow T hd,← one_add_mul] at he
  have hh := pos_of_mul_pos_right (he.trans_gt (sq_pos_of_pos B.lp)) (by linarith [B.ap])
  refine ⟨?_,(B.shallow T hd).symm ▸ mul_nonneg B.ap.le hh.le⟩
  have h : c*left P A a=(c-α)*(P.K a-A.M a) := by
    unfold left
    linear_combination -B.ga T
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (h ▸ mul_nonneg (B.ap.trans B.al).le hh.le) (sub_pos.mpr B.al))

lemma highSigns (hp : A.M a≤P.K a)
    (hc : P.Cap A a b (L-(1-ρ)*P.tail A b)) : 0≤P.cx A b := by
  have h (t : ℝ) (ht : t∈Icc a b) := (B.all t ht).1.inward_d (B.all t ht).2 (T.all t ht)
  have e := hc _ _ (h a (left_mem_Icc.mpr B.hab.le)).continuousAt.continuousWithinAt
    (fun t ht => h t (Ioc_subset_Icc_self ht))
  have hb := from_right B.hab
    (T.all a (left_mem_Icc.mpr B.hab.le)).dg.continuousAt.continuousWithinAt
    (fun t ht => ⟨_,(T.all t (Ioc_subset_Icc_self ht)).dg,(B.all t (Ioc_subset_Icc_self ht)).2.g⟩)
  simp only [inward,B.first,T.ja,B.init,tail] at e
  have H := mul_nonneg (sub_nonneg.mpr B.cp.le) ((B.atom_nonneg T hp).trans hb)
  unfold cx tail
  linarith only [H,B.ga T,B.scale,e,B.ke]
end Round
end Modes
end PL01.Family.PG.Action
