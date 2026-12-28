import Papers.StepMatch
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

open Trails

namespace Near
variable {C D : Sheet E δ}
variable (h₀ : Near R C M W G T Z A τ k l n) (d : Scale R δ A)
include h₀

include d in
lemma last (a₀ : NextAxis C M V e k l n) (hn : n+1=N) :
    Guaranteed M N δ A := by
  obtain ⟨f,hf,sol⟩ :=
    (h₀.data.fits d a₀.perp a₀.norm hn (Nat.zero_le n)).realize d.pos
  have hh : query f M N=query C.fn M N := by
    exact Oracle.agree fun i hi => h₀.match_old d a₀ hn sol (by omega : i≤ n)
      (h₀.opt i (by omega)) (h₀.proj i (by omega)) (a₀.fresh (by omega))
  have he := h₀.match_old d a₀ hn sol (Nat.zero_le n) h₀.zero
    (by simp [h₀.data.head]) (inner_zero_left _)
  refine ⟨f,hf,(congrArg Prod.fst he).trans h₀.log.start,?_⟩
  rw [hh]
  apply sol.out (C:=finalU A e)
  · rw [real_inner_self_eq_norm_sq,finalU,(d.unit_length a₀.norm).1,last_cost hn,
      show -(bill A n+A/half/2)+A/half/2= -bill A n by ring]
    exact mem_insert _ _
  rw [finalU,real_inner_smul_left,real_inner_comm _ e,a₀.fresh (show N≤ n+1 by omega),mul_zero]

end Near

end PL01.Family.Coin.Fixed.Core.Steps
