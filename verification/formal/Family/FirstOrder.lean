import Family.Lag
import PL01.Orbit
/-! Exact derivative in the momentum coefficient and existence of worst instances in original units. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Ultra
universe u
open UniformSpace

variable {p ℓ : ℝ}

variable {L μ ν : ℝ}

def coeff (κ : Param) (i : ℕ) := if i=0 then 1+κ.d else 0
def heavy (κ : Param) (β : ℝ) := terminal κ 2 (coeff κ) β

lemma move_heavy {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (κ : Param) (F : Smooth E) (x : E) (β : ℝ) :
    x+(heavy κ β).offset F x=pair (1+κ.d) β F.g x := by
  simp only [heavy,terminal,Point.shift,Point.offset,← add_assoc,opt_offset,correction,coeff,
    ite_true,ite_false,one_ne_zero,zero_smul,add_zero,zero_add,neg_zero,Function.iterate_succ_apply',
    Function.iterate_zero_apply,pair,step,gd]
  module

def allPairs (L μ ν β : ℝ) : Set ℝ :=
  {r | ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
    (f : E → ℝ) (g : E → E) (f₀ : ℝ) (x : E), Objective f g L μ f₀ ∧ Lower f g ν ∧
    (∃ u, f u=f₀) ∧ f₀ < f x ∧ r=(f (pair (optimal L μ ν) β g x)-f₀)/(f x-f₀)}

lemma allPairs_eq (H : Range L μ ν) (hi : Interior (μ/L) (ν/L)) (β : ℝ) :
    allPairs L μ ν β=ratios.{0} (param hi).p (param hi).lower (heavy (param hi) β) := by
  let κ := param hi
  have hL := H.pos
  have hk : (1+κ.d)/L=optimal L μ ν := by rw [optimal,bestStep,dite_eq_left hi];rfl
  ext r
  constructor
  · rintro ⟨E,a,b,c,f,g,f₀,x,B,hl,_,hx,rfl⟩
    refine ⟨E,a,b,c,B.normalize hL,x,by rw [param_p];exact B.normalized_pl hL,
      by rw [param_lower];exact normalize_lower B hL hl,
      B.normalized_nn hL,mul_pos (inv_pos.mpr hL) (sub_pos.mpr hx),?_⟩
    rw [move_heavy,pair_normalize B hL,hk]
    exact (mul_div_mul_left _ _ (inv_pos.mpr hL).ne').symm
  rintro ⟨E,a,b,c,F,x,hp,hl,hn,hx,rfl⟩
  rw [param_p] at hp
  rw [param_lower] at hl
  obtain ⟨u,_,hu,_⟩ := orbit_limit hi.hp hi.hp' zero_lt_one (by norm_num) hp hn x
  refine ⟨E,a,b,c,_,_,0,x,scale_obj hL hp hn,scale_lower hL hl,
    ⟨u,by rw [hu,mul_zero]⟩,mul_pos hL hx,?_⟩
  rw [move_heavy,pair,pair,unscale hL,← hk,div_mul_cancel₀ _ hL.ne',sub_zero,sub_zero,
    mul_div_mul_left _ _ hL.ne']
  rfl

def worstPair (L μ ν β : ℝ) := sSup (allPairs L μ ν β)

lemma translated (H : Range L μ ν) (hi : Interior (μ/L) (ν/L)) (β : ℝ) :
    IsGreatest (allPairs L μ ν β) (performance (param hi) 2 (coeff (param hi)) β) := by
  rw [allPairs_eq H hi β]
  exact max_terminal _ _ _ _

theorem pair_max (H : Range L μ ν) (hμ : μ < L) (hν : ν < μ) (β : ℝ) :
    IsGreatest (allPairs L μ ν β) (worstPair L μ ν β) := by
  have h := translated H (H.interior hμ hν) β
  rw [worstPair,h.csSup_eq]
  exact h

theorem pair_slope (H : Range L μ ν) (hi : Interior (μ/L) (ν/L)) :
    worstPair L μ ν 0 = lineRate L μ ν^2 ∧
    HasDerivAt (worstPair L μ ν)
      (-2*(1+(param hi).d)*(param hi).energy*lineRate L μ ν) 0 := by
  have he : worstPair L μ ν=performance (param hi) 2 (coeff (param hi)) :=
    funext fun β => (translated H hi β).csSup_eq
  rw [he,lineRate,optimum_interior hi,start_rate]
  refine ⟨rfl,?_⟩
  have hd := sensitivity (param hi) 2 (coeff (param hi))
  have eq (κ : Param) : (-∑ i ∈ Finset.range 2, coeff κ i*overlap κ 2 i) =
      -2*(1+κ.d)*κ.energy*κ.Q := by
    norm_num [Finset.sum_range_succ,coeff,overlap]
    ring
  rw [eq] at hd
  exact hd

#print axioms pair_slope
end PL01.Family.Ultra
