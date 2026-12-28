import Papers.StepFirst
import Papers.StepGame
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

theorem hard (acc : Access M N k l) (d : Scale R δ A) : Guaranteed M N δ A := by
  obtain ⟨W,hW,hx⟩ := acc.1.start
  have hL := (cap_mono (Nat.zero_le N) k l).trans acc.2
  have h : finrank ℝ W + 1 ≤ cap k l 0 := by simp [cap,hW]
  obtain ⟨e,he,ho⟩ := Oracle.fresh W (h.trans hL)
  have hp : M []∈(ℝ ∙ e)ᗮ := by
    apply (mem_orthogonal' _ _).mpr
    intro z hz
    obtain ⟨a,rfl⟩ := mem_span_singleton.mp hz
    rw [real_inner_smul_right,real_inner_comm e (M []),ho _ (hx ()),mul_zero]
  obtain ⟨C,hC⟩ := seed d (initial_data d he) (show ℝ ∙ e ≤ extended W e from le_sup_right)
    ((Oracle.Ill.Roof.extend_rank W e).trans h) (mem_sup_left (hx ())) hp
  exact hC.done acc d

end PL01.Family.Coin.Fixed.Core.Steps
