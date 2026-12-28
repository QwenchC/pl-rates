import Papers.GladeDense
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

def step (n : ℕ) : ℚ := 1/(n+1:ℚ)
def approx (n : ℕ) (x : ℚ) : ℚ := (Nat.sqrt ⌊max x 0*(n+1:ℚ)^2⌋₊ : ℚ)/(n+1:ℚ)

lemma step_pos (n : ℕ) : 0< step n := by unfold step; positivity
lemma step_lim : Tendsto (fun n : ℕ => (step n:ℝ)) net (𝓝 0) := by
  simp only [step,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.mono_left net_le

lemma approx_root (n : ℕ) (x : ℚ) :
    (approx n x:ℝ)≤√(x:ℝ) ∧ √(x:ℝ)≤approx n x+(step n:ℝ) := by
  let X := max x 0*(n+1:ℚ)^2
  let k := Nat.sqrt ⌊X⌋₊
  have h₁ : (k:ℚ)^2≤X := by
    have ht : k^2≤⌊X⌋₊ := by rw [sq];exact Nat.sqrt_le _
    exact (show (k:ℚ)^2≤(⌊X⌋₊:ℚ) by exact_mod_cast ht).trans
      (Nat.floor_le (show 0≤X by unfold X;positivity))
  have h₂ : X≤(k+1:ℚ)^2 := by
    have he : ⌊X⌋₊+1≤(k+1)^2 := Nat.lt_succ_sqrt' _
    exact (Nat.lt_succ_floor X).le.trans (by exact_mod_cast he)
  unfold X at h₁ h₂
  have he : (k:ℝ)^2 ≤ max (x:ℝ) 0*(n+1:ℝ)^2 := by exact_mod_cast h₁
  have hf : max (x:ℝ) 0*(n+1:ℝ)^2 ≤ (k+1:ℝ)^2 := by exact_mod_cast h₂
  rw [show approx n x=(k:ℚ)/(n+1:ℚ) from rfl,step]
  push_cast
  have hr : √(x:ℝ)^2=max (x:ℝ) 0 := by
    rcases le_total (0:ℝ) (x:ℝ) with h|h
    · rw [sq_sqrt h,max_eq_left h]
    rw [sqrt_eq_zero_of_nonpos h,max_eq_right h,zero_pow (by decide : 2≠0)]
  constructor
  · apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [hr,div_pow,div_le_iff₀ (by positivity)]
    exact he
  rw [←add_div]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hr,div_pow,le_div_iff₀ (by positivity)]
  exact hf

lemma approx_lim {f : ℕ → ℚ} (h : Tendsto (fun i => (f i:ℝ)) net (𝓝 x)) :
    Tendsto (fun i => (approx i (f i):ℝ)) net (𝓝 √x) := by
  have hl := h.sqrt.sub step_lim
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl h.sqrt
    (fun i => sub_le_iff_le_add.mpr (approx_root _ _).2) (fun i => (approx_root _ _).1)

end PL01.Family.Coin.Noise.Compute
