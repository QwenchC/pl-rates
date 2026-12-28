import Papers.StepFinal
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

omit [FiniteDimensional ℝ E] in
lemma initial_data (d : Scale R δ A) (hn : ‖e‖=1) :
    Data R (ℝ ∙ e) (fun _ => finalU A e) (fun _ => finalU A e) (finalZ A 0 e) A 0 0 := by
  have he : e ∈ (⊥ : Submodule ℝ E)ᗮ := by simp
  obtain ⟨hz,hS,hp⟩ := more_axis he hn (div_pos d.Ap half_pos) (zero_mem _)
  rw [extended,bot_sup_eq] at hz
  obtain ⟨hu,hl⟩ := d.unit_length hn
  have hU : finalU A e∈ℝ ∙ e := Submodule.smul_mem _ _ (mem_span_singleton_self _)
  have hG : Approx R (ℝ ∙ e) (fun _ => finalU A e) (finalZ A 0 e) A 0 0 := by
    refine ⟨fun _ _ => hU,fun _ _ => hl,?_,hz,fun _ _ => hp⟩
    intro i hi j hj
    have := Nat.eq_zero_of_le_zero hi;subst i
    have := Nat.eq_zero_of_le_zero hj;subst j
    simp [finalU,hu,anchor,wt_zero]
  refine ⟨hG,by have := R.enough;omega,le_rfl,R.radius.le,
    ?_,fun _ _ => hU,?_,rfl,hu,?_,?_⟩
  · rw [finalZ,hS];simp [past,one_div]
  · intro i hi
    rw [Nat.eq_zero_of_le_zero hi,Nat.cast_zero,finalU]
    linarith only [hl,R.positive]
  · intro i hi j hj
    rw [Nat.eq_zero_of_le_zero hi,Nat.eq_zero_of_le_zero hj,gap_same]
  intro i hi j hj
  rw [Nat.eq_zero_of_le_zero hi,Nat.eq_zero_of_le_zero hj,gap_same,off_zero]
  simp

end PL01.Family.Coin.Fixed.Core.Steps
