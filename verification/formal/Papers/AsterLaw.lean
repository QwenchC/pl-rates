import Papers.AsterRoll
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
namespace Roll
variable (F : Roll s r U W Ω)

include F
lemma velocity_time :
    Integrable (speed s r Ω) timeMeasure ∧
    (∫ t,speed s r Ω t ∂timeMeasure)=∫ x in s..r,Ω x/r^2 := by
  apply pull F.pos ⟨F.start,F.sorted⟩ (F.co.div_const (r^2))
  · intro t ht
    exact speed_left _ ht.2
  intro t ht
  have hr := F.pos
  rw [speed_right Ω ht.1]
  field_simp

lemma entries (ha : 0<a) (i j : Fin 3) :
    let f := fun t => (F.ramp i).make.density t*(F.ramp j).make.density t/(2*a*speed s r Ω t)
    Integrable f timeMeasure ∧ (∫ t,f t ∂timeMeasure)=∫ x in s..r,prod W Ω i j x/(2*a) := by
  apply pull F.pos ⟨F.start,F.sorted⟩ ((F.product i j).div_const (2*a))
  · intro t ht
    rw [(F.ramp i).empty ht.2,zero_mul,zero_div]
  intro t ht
  have hr := F.pos
  have hu := clock_lt hr ht
  have hΩ := F.po _ ⟨hu.1.le,hu.2⟩
  rw [F.value i ht,F.value j ht,speed_right Ω ht.1,prod]
  field_simp

omit F in
def law (F : Roll s r U W Ω) (ha : 0<a) : Law a where
  law i := (F.ramp i).make
  «ω» := speed s r Ω
  omega_int := F.velocity_time.1
  omega_pos := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rcases le_or_gt t (s/r) with h|h
    · rw [speed_left Ω h]
      exact ⟨le_rfl,fun _ i => (F.ramp i).empty h⟩
    rw [speed_right Ω h]
    have hx := clock_lt F.pos ⟨h,ht.2⟩
    have hg := div_pos (F.po _ ⟨hx.1.le,hx.2⟩) F.pos
    exact ⟨hg.le,fun he => (hg.ne' he).elim⟩
  entries i j := (F.entries ha i j).1

lemma L_eq (ha : 0<a) (i j : Fin 3) :
    (F.law ha).L i j=area s r (prod W Ω i j)/(2*a) := by
  unfold area
  rw [← intervalIntegral.integral_div]
  exact (F.entries ha i j).2
lemma U_eq (ha : 0<a) (i : Fin 3) : (F.law ha).U i=U i := (F.ramp i).total
lemma W_eq (ha : 0<a) (i : Fin 3) (ht : t∈Ioc (s/r) 1) :
    (F.law ha).W i t=W (r*t) i := F.value i ht
lemma omega_eq (ha : 0<a) (ht : t∈Ioc (s/r) 1) :
    (F.law ha).ω t=Ω (r*t)/r := speed_right _ ht.1
end Roll

end PL01.Family.TwoQuery.Pattern
