import Papers.SeedPlan
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}

def avg (n : ℕ) (f : ℕ → E) : E := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f i

lemma avg_const (hn : 0 < n) (a : E) : avg n (fun _ => a)=a := by
  have hp : (n : ℝ) ≠ 0 := by positivity
  simp only [avg,Finset.sum_const,Finset.card_range,←Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ hp a

lemma avg_add (n : ℕ) (f g : ℕ → E) :
    avg n (fun i => f i+g i) = avg n f+avg n g := by
  simp [avg,Finset.sum_add_distrib,smul_add]

lemma avg_sub (n : ℕ) (f g : ℕ → E) :
    avg n (fun i => f i-g i) = avg n f-avg n g := by
  simp [avg,Finset.sum_sub_distrib,smul_sub]

lemma avg_mul (n : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    avg n (fun i => a*f i)=a*avg n f := by
  rw [avg,avg,←Finset.mul_sum,smul_eq_mul,smul_eq_mul,mul_left_comm]

lemma avg_mono {f g : ℕ → ℝ} (h : ∀ i, i < n → f i ≤ g i) : avg n f ≤ avg n g := by
  simp only [avg,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi))
    (by positivity)

lemma avg_upper (hn : 0 < n) {f : ℕ → ℝ} {c : ℝ} (h : ∀ i, i < n → f i ≤ c) :
    avg n f ≤ c := (avg_mono (g:=fun _ => c) h).trans_eq (avg_const hn c)

lemma avg_lower (hn : 0 < n) {f : ℕ → ℝ} {c : ℝ} (h : ∀ i, i < n → c ≤ f i) :
    c ≤ avg n f := (avg_const hn c).symm.trans_le (avg_mono (f:=fun _ => c) h)

lemma avg_norm (hn : 0 < n) {f : ℕ → E} {c : ℝ} (h : ∀ i, i < n → ‖f i‖ ≤ c) :
    ‖avg n f‖ ≤ c := by
  apply le_trans _ (avg_upper hn (f:=fun i => ‖f i‖) h)
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),avg,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

lemma avg_inner (n : ℕ) (x : E) (f : ℕ → E) :
    avg n (fun i => ⟪x,f i⟫)=⟪x,avg n f⟫ := by
  simp only [avg,real_inner_smul_right,inner_sum,smul_eq_mul]

lemma avg_inner' (n : ℕ) (x : E) (f : ℕ → E) :
    avg n (fun i => ⟪f i,x⟫)=⟪avg n f,x⟫ := by
  simp only [avg,real_inner_smul_left,sum_inner,smul_eq_mul]

end PL01.Family.Coin.Seeds.Interval
