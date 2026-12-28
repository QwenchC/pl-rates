import Papers.StepData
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

omit [FiniteDimensional ℝ E]
def push (n : ℕ) (G : ℕ → E) (x : E) (i : ℕ) := if i≤ n then G i else x

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma push_old (G : ℕ → E) (x : E) (hi : i≤ n) : push n G x i=G i := ite_eq_left hi
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma push_new (n : ℕ) (G : ℕ → E) (x : E) : push n G x (n+1)=x := ite_eq_right (by omega)

lemma off_zero (i : ℕ) : off i i=0 := by unfold off;omega

lemma gap_same (A : ℝ) (G T : ℕ → E) (i : ℕ) : gap A G T i i=0 := by
  unfold gap offset;ring

lemma gap_old (hi : i≤ n) (hj : j≤ n) :
    gap A (push n G U) (push n T Y) i j=gap A G T i j := by
  simp only [gap,offset,push_old _ _ hj,push_old _ _ hi]

lemma offset_new (h : ⟪U,Y-T n⟫=A) :
    offset A (push n G U) (push n T Y) (n+1) = -bill A n+⟪U,T n⟫ := by
  rw [offset,push_new,push_new,bill_next]
  rw [inner_sub_right] at h
  linarith only [h]

lemma walls_next (n : ℕ) (A : ℝ) (G T : ℕ → E) (U Y : E) :
    walls A (push n G U) (push n T Y) (n+1) =
      insert (U,offset A (push n G U) (push n T Y) (n+1)) (walls A G T n) := by
  ext p
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases hi.eq_or_lt with rfl|hi
    · exact Or.inl (by rw [push_new])
    exact Or.inr ⟨i,by omega,by simp only [offset,push_old _ _ (Nat.le_of_lt_succ hi)]⟩
  rintro (rfl|⟨i,hi,rfl⟩)
  · exact ⟨n+1,le_rfl,by rw [push_new]⟩
  exact ⟨i,by omega,by simp only [offset,push_old _ _ hi]⟩

end PL01.Family.Coin.Fixed.Core.Steps
