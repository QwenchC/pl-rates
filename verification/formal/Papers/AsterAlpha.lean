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

def pairA (x y z k ρ s u γ : ℝ) : Lens :=
  ⟨ρ,1/z,s,u*γ*s,![1-x*k/y,k/y,0],![0,0,1/z]⟩
def tailA (x y z k s L α u γ : ℝ) : Lens :=
  ⟨1,L,α,u*γ*L,![1,0,0],![-x*k/(y*L),k/(y*L),s/(z*L)]⟩
def endA (x z s L α u γ : ℝ) : Vec :=
  ![u*(γ*L/α-x),u,u*γ*s/z]

structure WestLaw (x y z k V ρ s L α R u γ : ℝ) : Prop extends West x y z k V ρ s L α R where
  steep : 0<k
  last : 0<α
  gain : 0<u
  diff : x<x^2+y^2
  before : s<1/z
  weight : γ=y/k
namespace WestLaw
variable (N : WestLaw x y z k V ρ s L α R u γ)
include N

lemma gamma : 0<γ := by rw [N.weight]; exact div_pos N.pos N.steep
lemma slope : 0<1-x*k/y := by
  have hy := N.pos
  field_simp
  rw [zero_mul]
  apply pos_of_mul_pos_left _ hy.le
  have H : x*(x+y*k)=x := by rw [N.cent,mul_one]
  linarith [N.diff]
omit N in
lemma clean : ∑ i,(pairA x y z k ρ s u γ).Z i=1/z := by simp [pairA,Fin.sum_univ_succ]
lemma tap (hs : 0< s) : (pairA x y z k ρ s u γ).Ready := by
  refine ⟨⟨N.entry,hs⟩,mul_pos (mul_pos N.gain N.gamma) hs,?_,?_⟩
  · intro i
    fin_cases i
    · exact N.slope.le
    · exact (div_pos N.steep N.pos).le
    · exact le_rfl
  simp [pairA,Fin.sum_univ_succ,N.w_sq]
  have hy := N.pos
  field_simp
  linear_combination (norm:=ring) -k*N.cent
lemma last_ready : (tailA x y z k s L α u γ).Ready := by
  refine ⟨⟨N.exit,N.last⟩,mul_pos (mul_pos N.gain N.gamma) N.span,?_,?_⟩
  · intro i;fin_cases i <;> simp [tailA]
  simp [tailA,Fin.sum_univ_succ]
lemma joint : (pairA x y z k ρ s u γ).hi=(tailA x y z k s L α u γ).lo := N.mid.symm
lemma last_radius : (tailA x y z k s L α u γ).hi=R := N.finish.symm
end WestLaw

end PL01.Family.TwoQuery.Pattern
