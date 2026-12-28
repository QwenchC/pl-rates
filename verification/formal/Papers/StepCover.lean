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

def charge (A : ℝ) (i : ℕ) (Y : E) (w : E × ℝ) :=
  -bill A i-(w.2-⟪w.1,Y⟫)

def cover (A : ℝ) (G T : ℕ → E) (n : ℕ) (e : E) :=
  insert (finalU A e,-bill A n) (walls A G T n)

omit [FiniteDimensional ℝ E]
namespace Data
variable (H₀ : Data R P G T Z A τ n)
include H₀

lemma wall_cover (he : e∈Pᗮ) (hn : n+1=N) (ha : 0<A) (hi : i≤ n)
    {w : E × ℝ} (hw : w∈cover A G T n e) :
    ∃ j≤N, w.1=push n G (finalU A e) j ∧ 0≤charge A i (T i) w ∧
    A*(off i j:ℝ)-toll R.L N*τ≤charge A i (T i) w := by
  rcases hw with rfl|⟨j,hj,rfl⟩
  · have h₁ : charge A i (T i) (finalU A e,-bill A n)=A*(off i N:ℝ) := by
      have hh : off i N=n-i := by unfold off;omega
      simp only [charge,finalU,real_inner_smul_left,(P.mem_orthogonal' _).mp he _ (H₀.tip _ hi),
        mul_zero,bill,past,hh,Nat.cast_sub hi]
      ring
    refine ⟨N,le_rfl,by rw [← hn,push_new],?_⟩
    rw [h₁]
    exact ⟨by positivity,sub_le_self _ (mul_nonneg (R.toll_pos _).le H₀.nn)⟩
  refine ⟨j,by omega,by rw [push_old _ _ hj],H₀.signs i hi j hj,?_⟩
  apply le_trans _ (H₀.lower _ hi _ hj)
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_right _ H₀.nn
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) R.Lp.le)
  gcongr
  omega

end Data

end PL01.Family.Coin.Fixed.Core.Steps
