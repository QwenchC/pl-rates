import Papers.StepLast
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

variable {C D : Sheet E δ}

theorem Near.done (h : Near R C M W G T Z A τ k l n) (acc : Access M N k l)
    (d : Scale R δ A) : Guaranteed M N δ A := by
  induction ht : N-n generalizing n C W G T Z τ with
  | zero => have := h.data.age;omega
  | succ i ih =>
    obtain ⟨V,e,a₀⟩ := h.log.reserve acc h.data.age
    rcases (show n+1≤N from h.data.age).eq_or_lt with hn|hn
    · exact h.last d a₀ hn
    obtain ⟨q,hq,hX⟩ := choose C d.pos h.data.z (h.data.tip n le_rfl) A (query C.fn M (n+1))
    rcases le_or_gt ‖q‖ R.η with hr|hr
    · obtain ⟨D,W',G',T',Z',τ',h'⟩ := h.advance d a₀ hn (h.tilt d a₀ hq hr) hX
      exact ih h' (by omega)
    exact h.escape d acc a₀ hn hq hr hX

end PL01.Family.Coin.Fixed.Core.Steps
