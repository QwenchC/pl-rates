import Papers.FlintCross
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

def short (t δ : ℝ) := t^2*δ^3
def long (t δ : ℝ) := t^3*δ^5
def reward (t L : ℝ) := t^3/(2*L^2)
structure Tune (N : ℕ) (L t : ℝ) : Prop where
  tp : 0< t
  one : t≤1
  first : t*budget L≤1
  second : t*((L+1)*scale L N^2*L^2)≤1

lemma choose_tune (N : ℕ) (L : ℝ) : ∃ t, Tune N L t := by
  have h (z : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t*z≤1 :=
    ((continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (show (0:ℝ)*z<1 by simp))).filter_mono nhdsWithin_le_nhds |>.mono
        fun _ hx => le_of_lt hx
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), Tune N L t := by
    filter_upwards [self_mem_nhdsWithin,h 1,h (budget L),h ((L+1)*scale L N^2*L^2)]
      with t hp h₁ h₂ h₃
    exact ⟨hp,by simpa only [mul_one] using h₁,h₂,h₃⟩
  exact ht.exists

lemma short_pos (ht : 0< t) (hd : 0<δ) : 0< short t δ := by unfold short;positivity
lemma long_pos (ht : 0< t) (hd : 0<δ) : 0<long t δ := by unfold long;positivity
lemma reward_pos (ht : 0< t) (hl : 0<L) : 0<reward t L := by unfold reward;positivity

lemma parameter_order (ht : 0< t) (ht₁ : t≤1) (hd : 0<δ) (hd₁ : δ≤1) :
    long t δ≤ short t δ ∧ short t δ≤1 := by
  have he : long t δ=short t δ*(t*δ^2) := by unfold short long;ring
  have h (m : ℕ) : δ^m≤1 := pow_le_one₀ hd.le hd₁
  exact ⟨he.trans_le (mul_le_of_le_one_right (short_pos ht hd).le
    ((mul_le_of_le_one_right ht.le (h 2)).trans ht₁)),
    (mul_le_of_le_one_right (sq_nonneg _) (h 3)).trans (pow_le_one₀ ht.le ht₁)⟩

end PL01.Family.Coin.Fixed.Core.Star.Fair
