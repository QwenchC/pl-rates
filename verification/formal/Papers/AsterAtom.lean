import Papers.AsterCost
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def unitMass (u : ℝ) : Vec := ![0,u,0]
lemma atom_roll (hu : 0<u) : Roll 1 1 (unitMass u) (fun _ _ => 0) (fun _ => 1) := by
  refine ⟨⟨le_rfl,fun _ => continuousOn_const,continuousOn_const,
    fun _ => monotoneOn_const,fun _ _ => one_pos⟩,one_pos,zero_le_one,fun _ => le_rfl,?_⟩
  intro i
  fin_cases i
  · exact le_rfl
  · exact hu.le
  · exact le_rfl

def atomLaw (ha : 0<a) (hu : 0<u) : Law a := (atom_roll hu).law ha
lemma atom_U (ha : 0<a) (hu : 0<u) (i : Fin 3) :
    (atomLaw ha hu).U i=unitMass u i := (atom_roll hu).U_eq _ _
lemma atom_K (ha : 0<a) (hu : 0<u) : (atomLaw ha hu).K=0 := by
  rw [atomLaw,(atom_roll hu).cost_eq]
  simp [fee,area]
lemma atom_L (ha : 0<a) (hu : 0<u) (i j : Fin 3) : (atomLaw ha hu).L i j=0 := by
  rw [atomLaw,(atom_roll hu).L_eq]
  simp [area]
lemma atom_only (ha : 0<a) (hu : 0<u) : Coin.atom (atomLaw ha hu) 1 1=u :=
  ((atom_roll hu).ramp 1).point (by norm_num)
lemma atom_at (ha : 0<a) (hu : 0<u) (i : Fin 3) :
    ∀ᵐ t ∂((atomLaw ha hu).law i).μ,t=1 := by
  apply (((atom_roll hu).ramp i).bounded).mono
  intro t ht
  rw [div_one] at ht
  exact ht.2.antisymm ht.1
lemma atom_none (ha : 0<a) (hu : 0<u) (i : Fin 3) (ht : t≤1) :
    (atomLaw ha hu).W i t=0 :=
  ((atom_roll hu).ramp i).empty (by rwa [div_one])

end PL01.Family.TwoQuery.Pattern
