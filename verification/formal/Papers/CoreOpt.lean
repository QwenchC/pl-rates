import Papers.CoreAlign
import Papers.CoreTerms
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

namespace Core
open Finset
variable {N m : ℕ} {G H T : ℕ → E} {M D' : Table} {w h : ℕ → ℝ} {σ s v : ℝ}

variable {x : Shape N}

def target (x : Shape N) (b δ : ℝ) := 2*sumW N (damp x)^2*(1-δ*b)

set_option maxHeartbeats 1000000 in
theorem objective (hn : 0<N) (hk : k≤N) (hb : 0<b) (hd : 0<δ) (hu : δ*b ≤ 1)
    (hm : Match N k b δ x) (hx : Fits x) (ht : taxes N b δ (damp x) ≤ 1)
    (hF : State F δ) :
    target x b δ ≤ F.f 0-output F (absolute (serve x)) N := by
  let w := damp x
  let D' := serve x
  let G := grads F D'
  have hw : ∀ i≤N, 0≤w i := fun _ _ => sqrt_nonneg _
  have hl : ∀ i<N, 0 ≤ loss F D' i := fun i _ => hF.law.fees (sq_pos_of_pos hd) _ _
  have h1 := weighted hF.law hd hb hu (sum_nonnegative N hw) (test N k w hw F D')
  have h2 := align hk hm hx (M:=gram G) (gram_sym G)
  rw [square,testCost] at h2
  have h3 := taxes_le hk hb hd hu ht hl hw
  have h4 := debit_eq F D' k
  rw [gain hn]
  unfold target
  change 2*sumW N w^2*(1-δ*b) ≤ score N D' (gram G)+charges (loss F D') N
  change score N D' (gram G)-‖∑ i ∈ Finset.range (N+1),w i • G i‖^2=
    δ*((2*sumW N w/b)*gaps N k w D' (gram G)+δ*(2*sumW N w^2*(1-δ*b))*debit D' (gram G) k) at h2
  rw [←square] at h1
  rw [←square] at h2
  simp only [div_eq_mul_inv] at h1 h2 h3
  simp only [G,D',w] at h1 h2 h3 h4 ⊢
  linear_combination h1 - h2 + h3 - 2*sumW N (damp x)^2*(1-δ*b)*δ^2*h4 -
    2*sumW N (damp x)^2*(1-δ*b)*hF.norm

end Core

end Coin.Fixed
end PL01.Family
