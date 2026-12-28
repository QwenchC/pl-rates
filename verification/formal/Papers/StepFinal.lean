import Papers.StepAdvance
import Papers.StepEscape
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

def finalU (A : ℝ) (e : E) := √(A/half) • e
def finalZ (A : ℝ) (Z e : E) := Z+(√(A/half))⁻¹ • e

omit [FiniteDimensional ℝ E]
namespace Data
variable (H₀ : Data R P G T Z A τ n) (d : Scale R δ A)
include H₀ d

lemma finish (he : e∈Pᗮ) (hd : ‖e‖=1) (hn : n+1=N) :
    Approx R (extended P e) (push n G (finalU A e)) (finalZ A Z e) A τ N ∧
    ‖finalZ A Z e‖^2≤weight N/A-R.κ*τ^2 := by
  obtain ⟨hz,hS,hp⟩ := more_axis he hd (div_pos d.Ap half_pos) H₀.z
  have hu : finalU A e∈ extended P e :=
    mem_sup_right (Submodule.smul_mem _ _ (mem_span_singleton_self _))
  have hh : 0≤3*R.L*τ := mul_nonneg (by have := R.Lp;positivity) H₀.nn
  constructor
  · subst N
    apply H₀.toApprox.extend le_sup_left hu (d.unit_length hd).2 hz hp _ le_rfl
    · rw [finalU,(d.unit_length hd).1,wt_node]
      simp only [node,ite_true,sub_self,abs_zero];exact hh
    · intro i hi
      rw [finalU,real_inner_smul_left,(P.mem_orthogonal' _).mp he _ (H₀.mem _ hi),
        mul_zero,abs_zero]
      exact hh
    intro i hi
    rw [inner_add_right,real_inner_smul_right,Oracle.Ill.Roof.polar (H₀.mem _ hi) he,
      H₀.pair _ hi,mul_zero,add_zero]
  rw [finalZ,hS,past_last hn]
  have h := H₀.mass
  rw [one_div,inv_div,add_div];linarith only [h]

end Data

end PL01.Family.Coin.Fixed.Core.Steps
