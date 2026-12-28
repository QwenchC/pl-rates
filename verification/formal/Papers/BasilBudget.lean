import Papers.OrchidTable
import Papers.TrailArcSharp
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Uniform
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
variable {q : Plan} {j : Jet} {a K η p : ℝ}
def diameter (j : Jet) := 2*(-j.d₁)
def low (q : Plan) (j : Jet) :=
  |j.aa| *2.5^2+weigh (j.ah q) (j.bh q) j.ch*diameter j+|j.hh q| *(diameter j)^2+
    j.m₁*q.bf^2*(diameter j)^2/2+q.sigma*(diameter j)^2/4+q.k*j.J*2.5
def high (q : Plan) (j : Jet) :=
  weigh (j.ap q) (j.bp q) (j.cp q)+|j.ph q| *diameter j+q.ω*diameter j

structure Costs (q : Plan) : Prop where
  t : q.t ≤ 0.025
  diam : Interval.diam q ≤ 2*q.t
  base : Interval.base q ≤ 100*q.t^3
  lin : linear q ≤ 20*q.t^2
  high : quad q ≤ 2*q.t

lemma convert_costs (h : Scales q (Seeds.three q) (q.W/8) j) (ht : 0 < q.t)
    (hl : q.L=1-q.a) (ht' : q.t ≤ 0.025) (hd : diameter j ≤ 2)
    (l : low q j ≤ 100) (u : high q j ≤ 20) (v : |j.pp q| ≤ 2) :
    Costs q := by
  have he : diam q=q.t*diameter j := by
    change 2*q.width=_
    rw [h.width,diameter]; ring
  have ha : q.ap+q.L*diam q=q.t^2*j.ap q := by
    rw [←h.rp,hl]; simp only [Seeds.three,diam,Plan.width];ring
  have hb : q.ah+q.L*diam q=q.t^2*j.ah q := by
    rw [←h.rha,hl]; simp only [Seeds.three,diam,Plan.width];ring
  have hx : q.pureTerm (q.W/8)=q.t^3*j.aa := by simpa only [Seeds.three,sub_zero] using h.ra
  have hy : q.bp=q.t^2*j.bp q := by simpa only [Seeds.three,sub_zero] using h.rb
  refine ⟨ht',by rw [he,mul_comm];exact mul_le_mul_of_nonneg_right hd ht.le,?_,?_,?_⟩
  · have hh : base q=q.t^3*low q j := by
      rw [base,scatter,hx,hb,h.rhb,h.rhc,h.rhh,h.β,h.D,he]
      simp only [weigh,abs_mul,abs_pow,abs_of_pos ht,low]
      ring
    rw [hh,mul_comm]
    exact mul_le_mul_of_nonneg_right l (pow_nonneg ht.le _)
  · have hh : linear q=q.t^2*high q j := by
      rw [linear,ha,hy,h.rc,h.rhp,he]
      simp only [weigh,abs_mul,abs_pow,abs_of_pos ht,high]
      ring
    rw [hh,mul_comm]
    exact mul_le_mul_of_nonneg_right u (sq_nonneg _)
  rw [quad,hl,h.rpp,abs_mul,abs_of_pos ht,mul_comm]
  exact mul_le_mul_of_nonneg_right v ht.le

end PL01.Family.Coin.Seeds.Interval.Uniform
