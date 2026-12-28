import Papers.ModeLineIncome
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable {B : Seed p ℓ β L}

open PL01.Family.PG.Action
namespace Straight
variable (D : B.Straight)
variable {A : Ledger}
include D

omit D in
lemma ratio :
    Tendsto (fun t => (B.flow B.initial).t t/B.S t) (𝓝[>] (-B.z)) (𝓝 (-B.lineFactor)) := by
  rw [lineFactor,← neg_div]
  apply ((continuousAt_id.div_const B.v).continuousWithinAt (s:=Ioi (-B.z))
    (x:=-B.z)).tendsto.congr'
  filter_upwards [Ioc_mem_nhdsGT B.span] with t ht
  have := (B.run.strict t ht).1
  simp only [flow,id_eq]
  field_simp

omit D in
lemma mass : Tendsto (fun t => (B.flow B.initial).K t*B.S t) (𝓝[>] (-B.z)) (𝓝 B.initial) := by
  have e : Tendsto (B.flux B.initial) (𝓝[>] (-B.z)) (𝓝 B.initial) := by
    simpa only [B.flux_init] using
      (B.dflux B.initial B.first_mem).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (-B.z)))
  apply e.congr'
  filter_upwards [Ioc_mem_nhdsGT B.span] with t ht
  exact (div_mul_cancel₀ _ (B.run.strict t ht).1.ne').symm

structure Legal (B : Seed p ℓ β L) (A : Ledger) : Prop where
  paid : 0≤A.M B.z
  fee : A.M B.z≤(B.flow B.initial).K B.z
  cost : Tendsto (fun t => A.M t*B.S t) (𝓝[>] (-B.z)) (𝓝 B.initial)
  signs : ∀ t∈Ioc (-B.z) B.z,(B.flow B.initial).Signs A ℓ 1 t
  reg : (B.flow B.initial).Regular A (-B.z) B.z
  cap : (B.flow B.initial).FlatBudget A (-B.z) B.z B.initial

theorem upper (H : Legal B A) : Upper p ℓ β (1/L) := by
  obtain ⟨C,hc,he⟩ := B.uniform
  have u : (B.flow B.initial).Flat A p ℓ β L B.lineFactor B.initial B.penalty
      B.finalRate C (-B.z) B.z := by
    refine ⟨B.span,hc,B.run.hl,D.bp,B.high,B.lp,line_pos,penalty_pos,H.paid,
      H.fee.trans lowerK,B.s_pos,D.unit,D.gap,D.endX,D.endY,D.end1,D.end2,D.bal1,D.bal2,
      ?_,rfl,⟨B.F B.z/B.h,div_pos (B.f_pos B.last_mem) D.hp,D.rate,rfl,D.price_K⟩,
      D.energy,?_,D.limitS,D.limitT,D.limitX,D.limitY,ratio,mass,H.cost,?_,?_⟩
    · simp only [lineFactor,flow]
      ring
    · intro t ht
      have h := Ioc_subset_Icc_self ht
      exact ⟨B.at_point kpos h (B.run.strict t ht).1 D.unit zero_lt_one le_rfl
        (by rw [one_mul];exact D.v) (he t h),H.signs t ht⟩
    · simpa only [B.income_init] using!
        (B.dincome B.initial B.first_mem).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s:=Ioi (-B.z)))
    simpa only [B.same_box] using!
      (B.dbox B.initial B.first_mem).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (-B.z)))
  exact u.upper H.cap H.reg
end Straight
end Seed
end PL01.Family.PG.Transfer
