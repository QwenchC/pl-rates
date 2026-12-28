import Papers.WakeMotion
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {N : Grid ι}

lemma Route.time_strict (R : Route M δ I A) (hd : 0<δ) (ha : A.gap≠0) :
    speed M<A.t := by
  induction R with
  | start => exact (ha rfl).elim
  | @step I J A h prev sub he L ih =>
    rcases he.eq_or_lt with e|e
    · subst h
      rw [fly_zero] at ha ⊢
      exact ih ha
    have t := L.inc hd (Set.left_mem_Icc.mpr he) (Set.right_mem_Icc.mpr he) e
    simp only [fly_zero] at t
    exact (prev.speed_le hd).trans_lt t

lemma Route.price_total (R : Route M δ I A) (hd : 0<δ) :
    mass M≤ total (theta A) := sum_le_sum fun _ _ => R.price_up hd _

lemma Route.total_bound (R : Route M δ I A) (hd : 0<δ) :
    mass M*A.len≤ total A.first := by
  induction R with
  | start => simp [total,launch]
  | @step I J A h prev sub he L ih =>
    have h₁ : MonotoneOn (fun t => total (fly M δ J A t).first-mass M*(fly M δ J A t).len)
        (Set.Icc 0 h) := by
      apply rising
      intro t ht
      have R := prev.step sub ht.1 (L.shorten ht.2)
      have hs := L.scale _ ht
      refine ⟨_,(total_first_d hs.ne').sub ((length_d M δ J A t).const_mul (mass M)),?_⟩
      linarith only [mul_le_mul_of_nonneg_right (R.price_total hd) hs.le]
    have h₂ := h₁ (Set.left_mem_Icc.mpr he) (Set.right_mem_Icc.mpr he) he
    simp only [fly_zero] at h₂
    linarith only [ih,h₂]

lemma Route.total_pos (R : Route M δ I A) (hd : 0<δ) (ha : A.gap≠0) :
    0< total A.first := by
  have ht := R.time_strict hd ha
  have he := R.time
  have hl : 0<A.len := pos_of_mul_pos_right (by linarith only [ht,he] : 0<δ*A.len) hd.le
  exact (mul_pos R.mass_pos hl).trans_le (R.total_bound hd)

end PL01.Family.Coin.Fixed.Core.Saddle
