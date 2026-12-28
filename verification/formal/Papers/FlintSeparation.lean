import Papers.FlintDuo
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

def growth (L : ℝ) := 2+3*L^2
def scale (L : ℝ) (N : ℕ) := growth L ^ N*(2*L)

lemma growth_big (L : ℝ) : 1≤growth L := by unfold growth;linarith only [sq_nonneg L]
lemma scale_big (h : 0<L) (n : ℕ) : 2*L≤ scale L n :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (growth_big L))
lemma scale_grows (h : 0<L) (he : i≤j) : scale L i≤ scale L j :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (growth_big L) he) (by positivity)
lemma scale_pos (h : 0<L) (n : ℕ) : 0< scale L n := lt_of_lt_of_le (by positivity) (scale_big h n)

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma sum_span (G : Ix N → E) (L z : ℝ) (hn : (N:ℝ)+1≤L) (hz : 0≤z)
    (h : ∀ j, ‖G j‖≤z) : ‖∑ j,G j‖≤L*z := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => h j)).trans ?_)
  simpa [Ix] using mul_le_mul_of_nonneg_right hn hz

omit [CompleteSpace E] in
lemma diff_span {U W : Ix N → E} (hn : (N:ℝ)+1≤L) (hz : 0≤z) (p : Ix N)
    (he : D p=H p) (hd : ∀ j,|D p j|≤3*L) (hu : ∀ j<p, ‖U j-W j‖≤z) :
    ‖sumRow U D p-sumRow W H p‖≤L*(3*L*z) := by
  have hl : 0≤L := by linarith only [hn,Nat.cast_nonneg (α:=ℝ) N]
  rw [sumRow,sumRow,←sum_sub_distrib]
  apply sum_span _ _ _ hn (by positivity)
  intro j
  split
  next h =>
    rw [←he,←smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hd j) (hu j h) (norm_nonneg _) (by positivity)
  simp only [sub_zero,norm_zero];positivity

lemma delta_tip (F : Smooth E) (D H : Mat N) (i : ℕ) :
    ‖tip F (positions F D i)-tip F (positions F H i)‖≤2*‖positions F D i-positions F H i‖ := by
  rw [tip,tip,add_sub_add_comm,two_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (neg_lip F _ _))

lemma perturb_bound (_hL : 0≤L) (ha : |a|≤L) (hb : |b|≤L)
    (hc : |d|≤1) (he : |t|≤1) :
    |a+(d*b+t*a)|≤3*L := by
  have hv := mul_le_mul hc hb (abs_nonneg b) zero_le_one
  have hu := mul_le_mul he ha (abs_nonneg a) zero_le_one
  rw [←abs_mul,one_mul] at hv hu
  exact (abs_add_le _ _).trans (by linarith only [ha,hv,hu,abs_add_le (d*b) (t*a)])

end PL01.Family.Coin.Fixed.Core.Star.Fair
