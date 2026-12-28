import Papers.CragConnect
import Papers.CragGrid
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

lemma places (u : ℕ → ℝ) (he : u 0≤x) (hf : x<u n) :
    ∃ m< n,u m≤x ∧ x<u (m+1) := by
  induction n with
  | zero => exact (hf.not_ge he).elim
  | succ n ih =>
    rcases le_or_gt (u n) x with h|h
    · exact ⟨n,Nat.lt_succ_self _,h,hf⟩
    obtain ⟨m,hm,G⟩ := ih h
    exact ⟨m,hm.trans (Nat.lt_succ_self _),G⟩

def grid (i j : ℚ) (n m : ℕ) := i+m*((j-i)/n)

lemma grid_zero (i j : ℚ) (n : ℕ) : grid i j n 0=i := by simp [grid]
lemma grid_end (i j : ℚ) (hn : 0< n) : grid i j n n=j := by
  have h : (0:ℚ)< n := by exact_mod_cast hn
  rw [grid,mul_div_cancel₀ _ h.ne',add_sub_cancel]

lemma grid_range (he : i≤j) (hn : 0< n) (hm : m≤ n) :
    grid i j n m∈Icc i j := by
  have e : (0:ℚ)≤(j-i)/n := div_nonneg (sub_nonneg.mpr he) (Nat.cast_nonneg _)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) e),?_⟩
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (show (m:ℚ)≤ n by exact_mod_cast hm) e)).trans_eq
    (grid_end i j hn)

lemma grid_step (i j : ℚ) (n m : ℕ) :
    (grid i j n (m+1):ℝ)-grid i j n m=((j:ℝ)-i)/n := by
  simp only [grid,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_natCast,Nat.cast_succ]
  ring

variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Origin
variable (O : Origin S)

lemma ends : ∃ i j : ℚ,0< i ∧ i<j ∧ j<1 ∧ S.goal≤O.d*((j:ℝ)-i) ∧
    S.goal≤O.d-2*O.d*i := by
  have hd := O.dp
  obtain ⟨i,hi,he⟩ := exists_rat_btwn (show (0:ℝ)<(O.d-S.goal)/(2*O.d) from
    div_pos (sub_pos.mpr O.large) (by positivity))
  rw [lt_div_iff₀ (by positivity)] at he
  have ht : (i:ℝ)<1-(i:ℝ) := by
    apply lt_of_mul_lt_mul_right _ hd.le
    linarith only [he,S.gp]
  have hp : 0< i := by exact_mod_cast hi
  refine ⟨i,1-i,hp,?_,by linarith only [hp],?_,?_⟩
  · exact_mod_cast ht
  · push_cast;linarith only [he]
  linarith only [he]

lemma slope_cap (hi : 0< i) (hj : i≤j) (hj' : j<1) :
    (O.knot i j).slope*O.d≤S.strength*Mean.level S.data.fee S.star/i := by
  have hp : j∈Ioo (0:ℚ) 1 := ⟨hi.trans_le hj,hj'⟩
  have he : (0:ℝ)< i := by exact_mod_cast hi
  rw [le_div_iff₀ he]
  have ht : (S.data.turn j).k≤Mean.level S.data.fee S.star :=
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) zero_le_two)).trans (bound hp)
  have hb := S.valid.tip j hp
  have hc := mul_le_mul_of_nonneg_left (show (i:ℝ)≤j by exact_mod_cast hj)
    (mul_pos (O.positive i hp) O.dp).le
  rw [O.slope] at hc ⊢
  linarith only [hc,mul_le_mul_of_nonneg_left (hb.trans ht) S.pos.le,
    mul_nonneg S.pos.le (sq_nonneg (S.data.turn j).r)]
end Origin

end PL01.Family.Coin.Noise.OracleGame.Ladder
