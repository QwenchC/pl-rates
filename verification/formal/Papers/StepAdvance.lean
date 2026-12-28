import Papers.StepOnward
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

namespace Near
variable {C D : Sheet E δ}
variable (h₀ : Near R C M W G T Z A τ k l n) (d : Scale R δ A)
include h₀

include d in
lemma advance (a₀ : NextAxis C M V e k l n) (hn : n+1<N)
    (I : Input R C.P Z q e) (hX : aligned C A Z (T n) q (query C.fn M (n+1))) :
    ∃ D W' G' T' Z' τ', Near (δ:=δ) R D M W' G' T' Z' A τ' k l (n+1) := by
  have hc := h₀.data.grow I d hn
  obtain ⟨D,ha,hf,hw⟩ := h₀.extend d a₀ hc
  let U := answer R A Z q e
  let Y := nextY R A Z q e (T n)
  have hproj (i : ℕ) (hi : i≤ n+1) :
      query D.fn M i-δ • (push n T Y i-push n G U i)∈D.Pᗮ := by
    rw [hf.steps _ hi]
    rcases hi.eq_or_lt with h|h
    · subst i
      rw [push_new,push_new,show Y-U=T n+((2*A) • Z+q) by unfold Y U nextY;abel]
      exact hX.larger (h₀.data.tip _ le_rfl) I.z I.dev ha (a₀.fresh le_rfl)
    rw [push_old _ _ (Nat.le_of_lt_succ h),push_old _ _ (Nat.le_of_lt_succ h)]
    exact h₀.earlier a₀ ha i (Nat.le_of_lt_succ h)
  refine ⟨D,extended V e,push n G U,push n T Y,moveZ R A Z q e,raised τ q,hf.history h₀.log a₀ ha,
    ?_,hw,?_,?_,hproj⟩
  · rw [ha.big];exact hc
  · rw [hf.origin,h₀.zero,push_old _ _ (Nat.zero_le _)]
  intro i hi
  apply D.hit _ _ (lift_eq A δ _ _ _) (hproj _ hi)
  · rw [Sheet.points,ha.big,hw]
    exact hc.feasible d hi
  rw [hw];exact ⟨i,hi,rfl⟩

end Near

end PL01.Family.Coin.Fixed.Core.Steps
