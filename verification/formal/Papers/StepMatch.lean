import Papers.StepFits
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
lemma match_old (a₀ : NextAxis C M V e k l n) (hn : n+1=N)
    (sol : Trails.Solution (Trails.cone δ 0 (↑((extended C.P e)ᗮ) : Set E) (cover A G T n e)) f)
    (hi : i≤ n) (ho : C.opt x=(δ • T i,liftH δ A i))
    (hp : x-δ • (T i-G i)∈C.Pᗮ) (hx : ⟪x,e⟫=0) :
    response f x=response C.fn x := by
  have hz : x-δ • (T i-G i)∈(extended C.P e)ᗮ := by
    apply ortho_extend hp
    rw [inner_sub_left,real_inner_smul_left,hx,Oracle.Ill.Roof.polar
      (C.P.sub_mem (h₀.data.tip i hi) (h₀.data.mem i hi)) a₀.perp];ring
  have hw : (G i,offset A G T i)∈cover A G T n e := Or.inr ⟨i,hi,rfl⟩
  have h := sol.read hz (h₀.data.fits d a₀.perp a₀.norm hn hi)
    (show T i=T i-G i+G i by abel) hw rfl
  rw [Trails.Reads,sub_add_cancel,show x-δ • (T i-G i)-δ • G i=x-δ • T i by module] at h
  simp only [response,h.1,h.2,C.val,C.grad,ho,liftH,Trails.level,mul_neg,sub_eq_add_neg]

end Near

end PL01.Family.Coin.Fixed.Core.Steps
