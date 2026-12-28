import Papers.SpireGame
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

def allowance (δ : ℝ) (A : Jet (Ix N)) :=
  δ^2+A.t/Saddle.total A.first*δ*Saddle.total (theta A)

lemma charges_nn {h : ℕ → ℝ} (hp : ∀ i,0≤h i) (i : ℕ) : 0≤charges h i :=
  sum_nonneg fun k _ => hp k

lemma charges_le {h : ℕ → ℝ} (hp : ∀ i,0≤h i) (hi : i≤N) :
    charges h i≤charges h N :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun j _ _ => hp j)

lemma allowance_le (hk : k≤N) {h : ℕ → ℝ} (hp : ∀ i,0≤h i)
    (hd : 0<δ) (ht : 0<A.t) (hc : 0<Saddle.total A.first) (hv : ∀ i,0≤ theta A i)
    (D M : Mat N) :
    δ^2*charges h k+Saddle.bound δ A M (allGaps k D M h) ≤
      Saddle.bound δ A M (gap k D M)+allowance δ A*charges h N := by
  have h₁ : dotV (theta A) (allGaps k D M h)≤
      dotV (theta A) (gap k D M)+Saddle.total (theta A)*charges h N := by
    rw [dotV,dotV,Saddle.total,sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro j _
    have hj := charges_le hp (Nat.le_of_lt_succ j.isLt)
    rw [allGaps,paid,gap]
    have hv' := hv j
    linear_combination theta A j*hj+theta A j*charges_nn hp k
  unfold Saddle.bound allowance
  have ha := div_pos ht hc
  linear_combination δ^2*charges_le hp hk + (A.t/Saddle.total A.first)*δ*h₁

lemma Point.theta_pos (K : Point k δ B A) (i : Ix N) : 0< theta A i :=
  (K.price.first i).trans_le (K.price.arc.choose_spec.price_up K.price.pos _)

lemma Point.earn_pos (K : Point k δ B A) : 0<earn B :=
  mul_pos K.inv (mul_pos (by norm_num) (sq_pos_of_pos (K.localData.mu ▸ K.localData.mp)))

def remainder (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (D M : Mat N) :=
  meanLoss D M-mult B*tariff k δ (Saddle.total B.1) A D M

lemma Point.remainder_zero (K : Point k δ B A) (hk : k≤N) (hs : symm M) :
    remainder k δ B A (table B) M=0 := sub_eq_zero.mpr (K.all hk hs)

end PL01.Family.Coin.Fixed.Core.Star
