import Papers.TrailRead
import Papers.TrailPlane
import Papers.TrailWave
import Family.RLower
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

structure Bid where
  i : ℝ
  j : ℝ
  e : ℝ

def Bid.vec (b : Bid) (A B : E) := b.i • A+b.j • B
def Bid.lift (b : Bid) (A B : E) (l : ℝ) := l • A+b.vec A B

structure Basis (Z : Set E) (A B C : E) (x y s c : ℝ) : Prop where
  aa : ⟪A,A⟫=x
  bb : ⟪B,B⟫=y
  ab : ⟪A,B⟫=s
  cc : ⟪C,C⟫=c
  ac : ⟪A,C⟫=0
  bc : ⟪B,C⟫=0
  az : Perp Z A
  bz : Perp Z B
  cz : Perp Z C

structure Deal (δ : ℝ) (A B C : E) (Z : Set E) (L : Set (E × ℝ))
    (J : ℝ) (T : Set ℝ) (r₀ : ℝ → Bid) : Prop where
  first : origin A ∈ L
  initial : fits (δ^2) A Z L A (EA A)
  finish : ∃ J' ≤ J, (C,-J'+⟪C,C⟫/2) ∈ L
  covers : ∀ l ∈ T, 0 ≤ l →
    fits (δ^2) A Z L ((r₀ l).lift A B l) (r₀ l).e ∧
      ((r₀ l).vec A B,(r₀ l).e+⟪(r₀ l).vec A B,(r₀ l).lift A B l⟫) ∈ L

def Market (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (δ x J : ℝ) (T : Set ℝ) : Prop :=
  ∃ y s c, ∃ (r₀ : ℝ → Bid), 0 < x*y-s^2 ∧ 0 < c ∧
    ∀ {Z : Set E} {A B C : E}, Basis Z A B C x y s c → ∃ L, Deal δ A B C Z L J T r₀

variable {x y s c J : ℝ} {T : Set ℝ} {r₀ : ℝ → Bid} {Z : Set E} {L : Set (E × ℝ)}
def claim (δ : ℝ) (A B : E) (r₀ : ℝ → Bid) (l : ℝ) (z : E) : ℝ × E :=
  if 0 ≤ l then
    (level (δ^2) (r₀ l).e+‖z-δ • (r₀ l).vec A B‖^2/2,z-δ • (r₀ l).vec A B)
  else
    (level (δ^2) (EA A)+‖z-δ • (1-l) • A‖^2/2,z-δ • (1-l) • A)

open Oracle
theorem Deal.play (D : Deal δ A B C Z L J T r₀) (hd : 0<δ) (hz : (0:E) ∈ Z) :
    ∃ F : Smooth E, Model (δ^2) F ∧ F.f 0=1 ∧
      (∀ z ∈ Z, response F z=(1+‖z‖^2/2,z-δ • A)) ∧
      (∀ l ∈ T, ∀ z ∈ Z, response F (z+δ • l • A)=claim δ A B r₀ l z) ∧
      ∀ w, ⟪w,C⟫=0 → 1-δ^2*J ≤ F.f w := by
  obtain ⟨F,hF,h⟩ := D.initial.realize hd
  refine ⟨F,hF,by simpa using (h.start hz D.initial D.first).2,?_,?_,?_⟩
  · intro z hy
    have hi := h.start hy D.initial D.first
    exact Prod.ext hi.2 hi.1
  · intro l hl z hy
    rw [claim]
    split
    next hh =>
      obtain ⟨fit,hit⟩ := D.covers l hl hh
      have hi := h.read hy fit rfl hit rfl
      exact Prod.ext hi.2 hi.1
    next hh =>
      have hi := h.before hy D.initial D.first (le_of_not_ge hh)
      exact Prod.ext hi.2 hi.1
  · intro w hw
    obtain ⟨J',hj,hc⟩ := D.finish
    apply le_trans _ (h.out hc ((real_inner_comm _ _).trans hw))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hj (sq_nonneg δ)) _

end Coin.Trails
end PL01.Family
