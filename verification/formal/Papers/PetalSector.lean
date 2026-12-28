import Papers.PetalPrimitive
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C H K R V α β γ δ ε ρ σ τ ξ : ℝ}

structure Sector (v h k : ℝ) : Prop where
  pos : 0<v
  nn : 0≤k
  order : k≤h
namespace Sector
variable (D : Sector v h k)
include D
lemma hnn : 0≤h := D.nn.trans D.order
lemma sorted : reach v h≤reach v k := reach_anti D.pos D.nn D.order
lemma interior (ht : t∈Ioo (reach v h) (reach v k)) : t∈Ico (0:ℝ) v :=
  ⟨(reach_pos D.pos h).le.trans ht.1.le,ht.2.trans_le (reach_le D.pos k)⟩
lemma range (ht : t∈Icc (reach v h) (reach v k)) : t∈Icc (0:ℝ) v :=
  ⟨(reach_pos D.pos h).le.trans ht.1,ht.2.trans (reach_le D.pos k)⟩

lemma inv_int : IntervalIntegrable (fun x => 1/cap v x) volume (reach v h) (reach v k) := by
  rw [intervalIntegrable_iff,uIoc_of_le D.sorted]
  exact intervalIntegral.integrableOn_deriv_of_nonneg (prim_cont v).continuousOn
    (fun _ hx => prim_deriv (D.interior hx)) (fun _ hx => (one_div_pos.mpr (cap_pos (D.interior hx))).le)

theorem inv_eq : (∫ x in reach v h..reach v k, 1/cap v x)=angle v h k := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le D.sorted (prim_cont v).continuousOn
    (fun _ hx => prim_deriv (D.interior hx)) D.inv_int,prim_reach D.pos D.nn,
    prim_reach D.pos D.hnn,angle]
  ring
theorem area_eq : (∫ x in reach v h..reach v k, cap v x)=m₀ v h k := by
  have c : Continuous (fun x => (primitive v x+x*cap v x)/2) :=
    ((prim_cont v).add (continuous_id'.mul (cap_cont v))).div_const _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le D.sorted c.continuousOn
    (fun _ hx => area_deriv (D.interior hx)) ((cap_cont v).intervalIntegrable _ _),
    prim_reach D.pos D.nn,prim_reach D.pos D.hnn,cap_reach D.pos D.nn,
    cap_reach D.pos D.hnn,m₀,angle]
  ring

omit D in
lemma first_eq (v h k : ℝ) : (∫ x in reach v h..reach v k, x)=m₁ v h k := integral_id
omit D in
lemma id_sq (ht : t∈Icc (0:ℝ) v) (hv : 0<v) :
    t^2/cap v t=v^2*(1/cap v t-cap v t) := by
  by_cases e : cap v t=0
  · simp [e]
  have H := cap_sq ht
  field_simp at H
  field_simp
  linarith
lemma second_int : IntervalIntegrable (fun x => x^2/cap v x) volume (reach v h) (reach v k) := by
  refine ((D.inv_int.sub ((cap_cont v).intervalIntegrable _ _)).const_mul (v^2)).congr ?_
  rw [uIoc_of_le D.sorted]
  exact fun _ hx => (id_sq (D.range ⟨hx.1.le,hx.2⟩) D.pos).symm

theorem second_eq : (∫ x in reach v h..reach v k, x^2/cap v x)=m₂ v h k := by
  have he : EqOn (fun x => x^2/cap v x) (fun x => v^2*(1/cap v x-cap v x))
      (uIcc (reach v h) (reach v k)) := by
    rw [uIcc_of_le D.sorted]
    exact fun _ hx => id_sq (D.range hx) D.pos
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub D.inv_int ((cap_cont v).intervalIntegrable _ _),
    D.inv_eq,D.area_eq,m₂]
end Sector

end PL01.Family.TwoQuery.Pattern
