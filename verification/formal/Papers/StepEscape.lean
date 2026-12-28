import Papers.StepBeyond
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
lemma escape (acc : Access M N k l) (a₀ : NextAxis C M V e k l n) (hn : n+1<N)
    (hq : q∈C.P) (hs : R.η<‖q‖) (hX : aligned C A Z (T n) q (query C.fn M (n+1))) :
    Guaranteed M N δ A := by
  obtain ⟨u,hu,ht,a,ha,rfl⟩ := clip_ray hs hq
  have I := h₀.tilt d a₀ hu ht.le
  have hc := h₀.data.grow I d hn
  obtain ⟨D,hw,hf,hh⟩ := h₀.extend d a₀ hc
  refine Far.done (C:=D) (W:=extended V e) (Z:=moveZ R A Z u e)
    ⟨hf.history h₀.log a₀ hw,?_,?_,over_limit d h₀.data.radius ht hc.mass⟩ acc d.pos d.Ap hn
  · apply (h₀.tall d).grow d.Ap hf
    have hb := beyond I d hX ha (h₀.data.tip _ le_rfl) hw (a₀.fresh le_rfl)
      (by rw [offset,push_new,push_new])
    apply D.high d.pos _ _ hb (bill_nn d.Ap (n+1))
    · rw [hw.walls];exact mem_insert _ _
    rw [hw.walls,h₀.walls]
    rintro w (rfl|⟨i,hi,rfl⟩)
    · exact (real_inner_self_eq_norm_sq _).le
    exact I.dominates d (h₀.data.mem _ hi) (h₀.data.norm _ hi)
  rw [hw.big,hh]
  refine ⟨hc.z,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact hc.pair i hi

end Near

end PL01.Family.Coin.Fixed.Core.Steps
