import Papers.AsterDuo
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

/-- The second pair and its continuation, in gradient coordinates. -/
def pairB (x b z o w τ t u γ : ℝ) : Lens :=
  ⟨w,τ,t,u*γ*t,![0,1/b^2,1/z^2],![1/o,-x/(b^2*o),0]⟩
def tailB (x b z o t l β u γ : ℝ) : Lens :=
  ⟨b,l,β,u*γ*l,![0,1/b^2,0],![t/(o*l),-x*t/(b^2*o*l),1/(z^2*l)]⟩
def endB (x b z o t l β u γ e : ℝ) : Vec :=
  ![u*x,u*γ*(l/β-x*t/o)/b^2,u*(γ/z^2+e)]

structure EastLaw (x y z k V b o w τ t l β r u γ e : ℝ) : Prop
    extends East x y z k V b o w τ t l β r where
  unit : b<1
  x_pos : 0<x
  tap : 0< t
  before : t<τ
  last : 0<β
  gain : 0<u
  weight : γ=x*o/t
  atom : 0≤e
  level : e=o^2-γ*l*β
  face : e=0 ∨ l=β
namespace EastLaw
variable (N : EastLaw x y z k V b o w τ t l β r u γ e)
include N

lemma gamma : 0<γ := by
  rw [N.weight]
  exact div_pos (mul_pos N.x_pos N.front) N.tap
lemma diff : x<b^2 := by
  have hb := N.side
  apply (div_lt_one (by positivity : 0<b^2)).mp
  linarith [N.angle,mul_pos (N.tap.trans N.before) N.front]
lemma mass : γ*t=x*o := by
  rw [N.weight,div_mul_cancel₀ _ N.tap.ne']
lemma norm : o^2+x^2/b^2=1 := by
  have hb := N.side
  rw [N.orient]
  field_simp
  linarith [N.bs]
lemma startA : (pairB x b z o w τ t u γ).lo=V := N.left
lemma switch : (pairB x b z o w τ t u γ).hi=(tailB x b z o t l β u γ).lo := N.mid.symm
lemma finishB : (tailB x b z o t l β u γ).hi=r := N.finish.symm
lemma rise : V<reach w t := by
  rw [← N.left]
  exact reach_decreasing N.width N.head N.before
lemma open_time : V<r := N.rise.trans_le N.late
lemma pair_ready : (pairB x b z o w τ t u γ).Ready := by
  refine ⟨⟨N.entry,N.tap⟩,mul_pos (mul_pos N.gain N.gamma) N.tap,?_,?_⟩
  · intro i
    fin_cases i <;> simp [pairB] <;> positivity
  simp [pairB,Fin.sum_univ_succ,N.w_sq]
lemma tail_ready : (tailB x b z o t l β u γ).Ready := by
  refine ⟨⟨N.exit,N.last⟩,mul_pos (mul_pos N.gain N.gamma) N.span,?_,?_⟩
  · intro i
    fin_cases i <;> simp [tailB]
    positivity
  simp [tailB,Fin.sum_univ_succ]
end EastLaw

end PL01.Family.TwoQuery.Pattern
