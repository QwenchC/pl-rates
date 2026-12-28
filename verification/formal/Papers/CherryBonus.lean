import Papers.AlderBudget
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c K J : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}
variable {m : Mix N}

structure Bonus (N : ℕ) where
  e : ℝ
  ρ : ℝ
  a : Star.Row N

namespace Bonus
variable (b : Bonus N) (r : Profile N) (m : Mix N)
def sum (M : Mat N) := firstSum r.p (fun j => b.a j*M j j)
def rV := firstSum r.p (fun j => m.orig r.p j^2/b.a j)
def coeff := b.e*m.τ-(b.ρ+b.e*m.B r/2)*m.τ^2*b.rV r m
def gain := b.coeff r m*b.a 0*2/(1+r.δ^2)

def target (σ : ℝ) : Mat N := fun i j => if j < r.p then
    (if i=j then b.e*m.τ*b.a j else 0) +
    (if i=r.q then b.e*m.τ*m.orig r.p j else 0) +
    (if i=r.p then (σ*b.ρ-b.e)*m.τ*m.orig r.p j else 0)
  else 0

structure Good : Prop where
  charge : 0 < b.e
  rho : 0 ≤ b.ρ
  diag : ∀ j < r.p, 0 < b.a j
  small : b.e*r.A ≤ 1
  pos : 0 ≤ b.coeff r m

lemma expand (σ : ℝ) (M : Mat N) :
    linear (b.target r m σ) M=
      b.e*m.τ*(b.sum r M-Fair.crossing m.orig r.p r.q M)+
      σ*b.ρ*m.τ*firstSum r.p (fun j => m.orig r.p j*M r.p j) := by
  rw [linear,Finset.sum_comm,Bonus.sum,firstSum,Fair.crossing,firstSum,firstSum,
    ←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j < r.p
  · simp only [target,ite_eq_left hj,add_mul,ite_mul,zero_mul,
      Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  simp [target,hj]

lemma read (σ : ℝ) (D : Mat N) (F : Smooth E) :
    linear (b.target r m σ) (record F D)=
      b.e*m.τ*(b.sum r (record F D)-m.cross r F D)+
      σ*b.ρ*m.τ*⟪vectors F D r.p,Fair.sumRow (vectors F D) m.orig r.p⟫ := by
  rw [b.expand r m σ]
  simp only [Mix.cross,Fair.sumRow,firstSum,inner_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by
    split
    · rw [real_inner_smul_right,gram_record]
    rw [inner_zero_right]
end Bonus

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
