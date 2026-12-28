import Papers.LichenForce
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

structure Mix (N : ℕ) where
  orig : Mat N
  shared : Mat N
  c : ℝ
  τ : ℝ
  D : Star.Row N

namespace Mix
variable (m : Mix N) (r : Profile N)
def branch (s : ℝ) : Mat N := fun i j => if i=r.p then (m.c+s)*m.orig i j else m.shared i j
def plus := m.branch r m.τ
def minus := m.branch r (-m.τ)
def arm (F : Smooth E) := Fair.sumRow (vectors F (m.plus r)) m.orig r.p
def diff (F : Smooth E) := Fair.deltaG F (m.plus r) (m.minus r) r.p
def w (F : Smooth E) := (m.τ*‖m.arm r F‖)^2
def S (F : Smooth E) := r.joint F (m.plus r) (m.minus r)
def cross (F : Smooth E) (B : Mat N) := Fair.crossing m.orig r.p r.q (record F B)
def count := ∑ i, (theta r.last i / r.ω)*m.D i
def rowCost (j : Ix N) := ∑ i, if i < j then |m.shared j i| *m.D i else 0

structure Valid : Prop where
  τ : 0 < m.τ
  c : m.τ ≤ m.c
  nonneg : ∀ i, 0 ≤ m.D i
  pivot : 1 ≤ m.D r.p
  cover : ∀ i j : Ix N, r.p < j → j.val=i.val+1 → m.D i+m.rowCost j ≤ m.D j
end Mix

structure Duel (r : Profile N) (m : Mix N) (F : Smooth E) (X : E → ℝ → E) : Prop extends
    Stage r F X where
  inputs : m.Valid r

variable {m : Mix N}
namespace Duel
variable (w : Duel r m F X)
include w

lemma small (D : Mat N) (i : ℕ) (hi : i < N) :
    losses F D i ≤ 10*r.tax F D := by
  let j : Ix N := ⟨i+1,by omega⟩
  have hz := w.data.pay j
  let f := prices r.p r.δ r.price r.last
  have hh := losses_nn w.law w.data.dp D
  have he : ∀ j : Ix N, 0 ≤ localLoss (losses F D) j := by
    intro j
    unfold localLoss
    split
    · exact le_rfl
    exact hh _
  have hb : f.ζ j*localLoss (losses F D) j ≤ f.paid (losses F D) :=
    Finset.single_le_sum (f:=fun l => f.ζ l*localLoss (losses F D) l)
      (fun l _ => mul_nonneg (w.data.dual.fees l) (he l)) (Finset.mem_univ j)
  have hu : localLoss (losses F D) j=losses F D i := by simp [j,localLoss]
  have h := mul_le_mul_of_nonneg_right hz (he j)
  rw [hu] at h hb
  change _ ≤ f.ζ j*_ at h
  change _ ≤ 10*(spare r.p r.δ r.price r.last F D+f.paid (losses F D))
  linarith only [h,hb,w.data.dual.spare_nn w.law D]

omit w in
lemma side_nonneg : 0 ≤ m.w r F := by exact sq_nonneg _
lemma joint_pos : 0 ≤ m.S r F := w.toStage.joint_nn _ _
end Duel

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
