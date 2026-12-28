import Papers.ShoalStability
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}

lemma dot_origin (hn : 0<N) (hk : k<N) :
    dotV (share N) (origin N k)=width N k := by
  have h₁ := wt_pos hn
  rw [width,←Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [share,reference_gap hk]
  unfold coeff
  field_simp

lemma seed_time (hn : 0<N) : Saddle.speed (seed N)=√2 := by
  rw [Saddle.speed,mass_seed hn,sqrt_div (by norm_num),sqrt_one]
  have h : 0<√(2:ℝ) := by positivity
  field_simp

lemma device_zero (hn : 2≤N) (hk : k<N) (R : Device N k) :
    cap R (atZero N k)=√2*widthB N k := by
  have h₀ : 0<N := by omega
  have h := R.path.self_of_nhds
  have H := h.1
  have hg := h.2 (symmetric_seed _)
  change (R.row _).gap=pin (free N k) (origin N k) at hg
  have he := H.length_sq (symmetric_seed _)
  rw [hg] at he
  have hf : pin (free N k) (origin N k)=origin N k := gap_pin _ _ _
  change cap R (atZero N k)^2=2*dotV (weightsAt (seed N)) (pin _ (origin N k))/Saddle.mass (seed N) at he
  rw [hf,weights_seed h₀,dot_origin h₀ hk,mass_seed h₀] at he
  apply (sq_eq_sq₀ (zero_mass hn R).le (mul_pos (by positivity) (bpos hn k)).le).mp
  rw [he,mul_pow,Real.sq_sqrt (by norm_num),bsq hn]
  ring

lemma cap_lt (hn : 2≤N) (hk : k<N) (hi : i<N)
    (R : Device N k) (S : Device N i) (h : width N k<width N i) :
    cap R (atZero N k)<cap S (atZero N i) := by
  rw [device_zero hn hk,device_zero hn hi]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by have := width_pos (k:=k) hn;positivity)
    (mul_lt_mul_of_pos_left h (by norm_num))) (by positivity)

lemma strict_width (hn : 2≤N) (hi : i<N) (he : i≠N/2)
    (had : ¬(N=2*(N/2) ∧ i+1=N/2)) : width N (N/2)<width N i := by
  rw [Steps.width_explicit (Steps.middle hn),Steps.width_explicit hi]
  rcases lt_or_gt_of_ne he with h|h
  · have h1 : (i:ℝ)<↑(N/2:ℕ) := by exact_mod_cast h
    have h2 : (i:ℝ)+↑(N/2:ℕ)+1<N := by exact_mod_cast (show i+N/2+1<N by omega)
    linarith only [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]
  have h1 : (↑(N/2:ℕ):ℝ)< i := by exact_mod_cast h
  have h2 : (N:ℝ)< i+↑(N/2:ℕ)+1 := by exact_mod_cast (show N< i+N/2+1 by omega)
  linarith only [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)]

end PL01.Family.Coin.Fixed.Core.Star
