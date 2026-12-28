import Papers.AsterLens
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def chain (I J : Lens) := glue I.hi I.mass J.mass
def combined (I J : Lens) := glue I.hi I.thick J.thick

structure Duo (I J : Lens) (U : Vec) : Prop where
  first : I.Ready
  last : J.Ready
  join : I.hi=J.lo
  seam : I.along I.k=J.along J.h
  equal : I.c/I.k=J.c/J.h
  zero : ∑ i,I.Z i=I.h
  nonneg : ∀ i,0≤I.along I.h i
  bound : ∀ i,J.along J.k i≤U i
namespace Duo
variable {I J : Lens} (M : Duo I J U)
include M

lemma start : chain I J I.lo=I.along I.h := by
  rw [chain,glue_l _ _ M.first.sheet.sorted,M.first.start]
lemma joint : I.mass I.hi=J.mass I.hi := by
  rw [M.first.endval,M.seam,← M.last.start,← M.join]
lemma thick : I.thick I.hi=J.thick I.hi := by
  rw [M.first.bottom,show J.thick I.hi=J.c/(I.hi*J.h) from M.join.symm ▸ M.last.top]
  rw [mul_comm I.hi,mul_comm I.hi,← div_div,← div_div,M.equal]
lemma pieces : Seam I.lo I.hi J.hi I.mass J.mass I.thick J.thick :=
  ⟨M.first.sheet,by rw [M.join]; exact M.last.sheet,M.joint,M.thick⟩
lemma finish : chain I J J.hi=J.along J.k := by
  rw [chain,glue_r M.joint M.pieces.rhs.sorted,M.last.endval]
lemma end_thick : combined I J J.hi=J.c/(J.hi*J.k) := by
  rw [combined,glue_r M.thick M.pieces.rhs.sorted,M.last.bottom]
lemma roll : Roll I.lo J.hi U (chain I J) (combined I J) := by
  refine ⟨M.pieces.both,M.last.hi_pos,M.first.lo_pos.le,?_,?_⟩
  · rw [M.start]; exact M.nonneg
  rw [M.finish]
  exact M.bound

lemma fee_val : fee I.lo J.hi (chain I J) (combined I J)=
    J.hi^2*(∑ i,J.along J.k i)-J.hi*(J.c/(J.hi*J.k)) := by
  rw [chain,combined,M.pieces.fees,M.join,M.last.telescope,← M.join,M.first.telescope,
    M.first.initial M.zero,sub_zero]
  rw [loadAt,loadAt,loadAt,M.joint,M.thick,M.last.endval,M.last.bottom]
  ring
lemma cost (ha : 0<a) : (M.roll.law ha).K=(∑ i,J.along J.k i)-J.c/(J.hi^2*J.k) := by
  rw [M.roll.cost_eq,M.fee_val]
  have hr := M.last.hi_pos
  have hk := M.last.arc.last
  field_simp
lemma mat (ha : 0<a) (i j : Fin 3) :
    (M.roll.law ha).L i j=(I.mat i j+J.mat i j)/(2*a) := by
  rw [M.roll.L_eq,chain,combined,M.pieces.products,M.first.prod_eq,M.join,M.last.prod_eq]
lemma steps (i : Fin 3) :
    area I.lo J.hi (step (chain I J) (combined I J) i)=I.displacement i+J.displacement i := by
  rw [chain,combined,M.pieces.steps,M.first.step_eq,M.join,M.last.step_eq]
lemma energy_val (i : Fin 3) :
    area I.lo J.hi (energy (chain I J) i)=I.budget i+J.budget i := by
  rw [chain,M.pieces.work,M.first.energy_eq,M.join,M.last.energy_eq]
lemma duration : area I.lo J.hi (combined I J)=I.duration+J.duration := by
  have h := area_split M.first.sheet.sorted M.pieces.rhs.sorted M.pieces.both.co
    (g':=I.thick) (h':=J.thick) (fun _ ht => glue_l _ _ ht.2) (fun _ ht => glue_r M.thick ht.1)
  rw [combined,h,M.first.total,M.join,M.last.total]
end Duo

end PL01.Family.TwoQuery.Pattern
