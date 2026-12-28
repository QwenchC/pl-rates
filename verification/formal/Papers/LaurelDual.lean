import Papers.LaurelCollect
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E}
open Interp

def chargeRate (x : ℝ) (A : Jet (Ix N)) := x/Saddle.total A.first
def earn (x : ℝ) (A : Jet (Ix N)) := x/A.t

def prices (p : Ix N) (δ x : ℝ) (A : Jet (Ix N)) : Mass N where
  pivot := p
  α := earn x A*δ^2
  w i := chargeRate x A*δ*theta A i
  Q i j := chargeRate x A/2*A.second i j

def spare (p : Ix N) (δ x : ℝ) (A : Jet (Ix N)) (F : Smooth E) (D : Mat N) :=
  chargeRate x A*invoice (record F D) δ (Star.high δ F D p.val)
    (allGaps p.val D (record F D) (losses F D)) A
def slackSum (p : Ix N) (δ x : ℝ) (A : Jet (Ix N)) (F : Smooth E) (D : Mat N) :=
  spare p δ x A F D + (prices p δ x A).paid (losses F D)

structure Dual (p : Ix N) (δ x : ℝ) (A : Jet (Ix N)) : Prop where
  index : p.val < N
  scale : 0 < δ
  mul : 0 < x
  paid : 0 < Saddle.total A.first
  route : ∃ B I, Route B δ I A ∧ (∀ i,0 < Saddle.coef B Finset.univ i)
  fees : ∀ i : Ix N, 0 ≤ (prices p δ x A).ζ i

namespace Dual
variable (d : Dual p δ x A)
include d
lemma time : 0 < A.t := by
  obtain ⟨_,_,hr,_⟩ := d.route
  exact hr.tp d.scale
lemma rate : 0 < chargeRate x A := div_pos d.mul d.paid

lemma trial (w : Walks (δ^2) 0 (Coin.site F) X) (D : Mat N) :
    Trial (vectors F D) (record F D) δ (Star.high δ F D p.val)
      (allGaps p.val D (record F D) (losses F D))
      (Star.shift δ F X (positions F D p.val)) A.t :=
  ⟨gram_record _ _,Star.test w d.scale D d.index.le,d.scale,Star.high_nn d.scale D F _,d.time⟩

lemma spare_nn (h : Fixed.State F δ) (D : Mat N) : 0 ≤ spare p δ x A F D := by
  obtain ⟨_,hw⟩ := h.law.walk (sq_pos_of_pos d.scale)
  obtain ⟨_,_,hr,hp⟩ := d.route
  exact mul_nonneg d.rate.le (hr.weak_dual (d.trial hw D) fun i => (hp i).le)
end Dual

lemma Mass.paid_nn {m : Mass N} (hm : ∀ i, 0 ≤ m.ζ i) (hh : ∀ i, 0 ≤ h i) : 0 ≤ m.paid h :=
  sum_nonneg fun i _ => mul_nonneg (hm i) (by unfold localLoss;split;exact le_rfl;exact hh _)

lemma Dual.slack_nn (d : Dual p δ x A) (h : Fixed.State F δ) (D : Mat N) :
    0 ≤ slackSum p δ x A F D :=
  add_nonneg (d.spare_nn h D) (Mass.paid_nn d.fees (losses_nn h d.scale _))

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
