import Papers.StepLift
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

set_option maxHeartbeats 600000 in
omit [FiniteDimensional ℝ E] in
lemma ortho_extend (hx : x ∈ Pᗮ) (hz : ⟪x,e⟫=0) : x ∈ (P ⊔ ℝ ∙ e)ᗮ := by
  apply (mem_orthogonal' _ _).mpr
  intro z hvv
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sup.mp hvv
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hv
  rw [inner_add_right,(P.mem_orthogonal' _).mp hx _ hu,real_inner_smul_right,hz]
  simp


namespace Near
variable {C D : Sheet E δ}
variable (h₀ : Near R C M W G T Z A τ k l n) (d : Scale R δ A)
include h₀

include d
lemma extend (a₀ : NextAxis C M V e k l n)
    (hc : Data R (extended C.P e) (push n G U) (push n T Y) v A s (n+1)) :
    ∃ D : Sheet E δ, Adds C D e U (offset A (push n G U) (push n T Y) (n+1)) ∧
      Follows C D M n ∧ D.H=Steps.walls A (push n G U) (push n T Y) (n+1) := by
  let r := offset A (push n G U) (push n T Y) (n+1)
  have hv (i : ℕ) (hi : i≤ n) : Wall δ (U,r) (δ • T i) ≤ liftH δ A i := by
    have h := hc.feasible d (hi.trans (Nat.le_succ _))
    have hw : (U,r)∈Steps.walls A (push n G U) (push n T Y) (n+1) := by
      rw [walls_next];exact mem_insert _ _
    have hl := h.2.2 _ hw
    rwa [push_old _ _ hi] at hl
  have h0 : Wall δ (U,r) (C.opt 0).1 ≤ (C.opt 0).2 := by
    rw [h₀.zero];exact hv 0 (Nat.zero_le _)
  have hu := hc.mem _ le_rfl
  rw [push_new] at hu
  obtain ⟨D,h⟩ := add_sheet C a₀.perp a₀.norm hu h0
  refine ⟨D,h,h.follows a₀ h0 ?_,?_⟩
  · intro i hi
    rw [h₀.opt _ hi]
    exact hv _ hi
  rw [h.walls,h₀.walls,walls_next]

omit d in
lemma earlier (a₀ : NextAxis C M V e k l n) (h : Adds C D e U r) (i : ℕ) (hi : i≤ n) :
    query C.fn M i-δ • (T i-G i)∈D.Pᗮ := by
  rw [h.big]
  apply ortho_extend (h₀.proj i hi)
  have he := Oracle.Ill.Roof.polar (C.P.sub_mem (h₀.data.tip i hi) (h₀.data.mem i hi)) h.axis
  rw [inner_sub_left,real_inner_smul_left,
    a₀.fresh (hi.trans (Nat.le_succ _)),he]
  ring

end Near

end PL01.Family.Coin.Fixed.Core.Steps

