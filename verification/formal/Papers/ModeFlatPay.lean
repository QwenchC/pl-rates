import Papers.ModeFlat
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}
variable {w : ℝ}
namespace Flat
variable (B : P.Flat A p ℓ β L m k σ w C a b)
variable (T : P.FlatTotals A a b)
include B T

omit T in
lemma cost : A.M b*P.t b*(1-P.s b)≤σ*(β-ℓ) := by
  have ht : 0<P.t b := by rw [B.last];exact mul_pos B.mp B.sp
  have h : σ*(β-ℓ)=L*(1-P.t b) := by
    rw [B.last]
    linear_combination -B.bal2-m*B.scale
  rw [h,mul_assoc]
  apply mul_le_mul B.fee _ (mul_nonneg ht.le (sub_nonneg.mpr B.se.le)) B.lp.le
  have h1 := B.gap.trans B.se
  exact (mul_le_of_le_one_left (sub_nonneg.mpr B.se.le) h1.le).trans
    (sub_le_sub_left B.gap.le _)

omit T in
lemma tilt : Tendsto (fun t => A.M t*P.t t) (𝓝[>] a) (𝓝 (k*(-m))) := by
  apply (B.price.mul B.ratio).congr'
  filter_upwards [Ioc_mem_nhdsGT B.hab] with t ht
  have hp := (B.all t ht).1.pos
  field_simp

lemma lowSign (hd : ∀ t∈Ioc a b, A.D t=0) : 0≤P.lineCharge A β σ b := by
  have e : Tendsto (P.outflow A) (𝓝[>] a) (𝓝 (0-0-k*(-m))) :=
    (T.j.sub T.t).sub B.tilt
  have h := same B.hab e (fun t ht => by
    have hg := (B.all t ht).1.outflow_d (B.all t ht).2 (T.all t ht)
    rw [hd t ht,mul_zero] at hg
    exact hg)
  rw [outflow] at h
  unfold lineCharge
  linarith only [B.total T,h,B.bal1,B.bal2,B.cost]

lemma highSign (hc : P.Cap A a b k) : 0≤P.lineCharge A β σ b := by
  have e : Tendsto (P.inward A 1) (𝓝[>] a) (𝓝 (0-1*0-k)) :=
    (T.j.sub (T.g.const_mul 1)).sub B.price
  have h := hc _ _ e (fun t ht =>
    (B.all t ht).1.inward_d (B.all t ht).2 (T.all t ht))
  rw [inward] at h
  unfold lineCharge
  linarith only [h,mul_nonneg B.sn (sub_nonneg.mpr B.hi.le)]
end Flat
end Modes
end PL01.Family.PG.Action
