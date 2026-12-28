import Papers.TrailArcAxes
import Papers.TrailArcLimits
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

namespace Arc
open Seeds

open Module Oracle Coin.Finite
variable {p η b : ℝ} {n : ℕ}
def resists (F : Smooth E) (b : ℝ) :=
  ∀ l i j : ℝ, b ≤ F.f ((-i) • F.g 0+(-j) • F.g ((-l) • F.g 0))

def hardAt (p : ℝ) (d : ℕ) : Set ℝ :=
  {b | ∃ F : Smooth (Space d), ConvexPL p F ∧ F.f 0=1 ∧ resists F b}
def hard (p : ℝ) : Set ℝ := ⋃ d,hardAt p d
def informed (p : ℝ) := sSup (hard p)
def fixed (p : ℝ) (d : ℕ) := sSup (hardAt p d)
def floor₃ := curve fun η => (longKit a₀ K₃ η).coeff
def ceil₃ := curve fun η => (Seeds.tri a₀ K₃ η).top
def design (η : ℝ) := setup (forThree a₀ K₃ η)
def rad (η : ℝ) := √(η^3)

lemma capital (h : Band p η) : Fund (design η) (rad η) := by
  have hv:=h.pos
  exact fund (waveTri a_pos.le a_sq k₃pos.le k₃cube h.pos h.small)
    (boundTri a_pos.le a_sq k₃pos.le k₃cube h.pos h.small)
    (sqrt_pos.mpr (by positivity)) (sq_sqrt (by positivity))

lemma bill (h : Band p η) :
    1-(rad η)^2*(design η).cost=benchmark a₀ η (longKit a₀ K₃ η).coeff := by
  have hv:=h.pos
  rw [rad,sq_sqrt (by positivity)]
  exact (waveTri a_pos.le a_sq k₃pos.le k₃cube h.pos h.small).rate

theorem lower_dim (h : Band p η) (hn : 4 ≤ n) :
    benchmark a₀ η (longKit a₀ K₃ η).coeff ∈ hardAt p n := by
  obtain ⟨F,hF,h0,hr⟩ := dimension_four (E:=Space n) (capital h) (by simpa [Space] using hn)
  rw [bill h] at hr
  have hv:=h.pos
  rw [rad,sq_sqrt (by positivity)] at hF
  rw [h.rep]
  exact ⟨F,hF,h0,hr⟩

lemma resists.policy {F : Smooth E} (h : resists F b) (q : Plan) (i c w : ℝ) :
    b ≤ F.f (query F (Seeds.policy q i c w) 2) := by
  change b ≤ F.f (q.blend (-F.g 0) (c • (-F.g 0)+w • (-F.g ((1+i) • (-F.g 0)))))
  have he := h (1+i) ((1+2*q.cost)⁻¹*(c+2*q.cost)) ((1+2*q.cost)⁻¹*w)
  rw [neg_smul (1+i),←smul_neg] at he
  convert he using 2
  unfold Plan.blend
  module

lemma ceiling (h : Band p η) (hb : b ∈ hard p) :
    b ≤ benchmark a₀ η (Seeds.tri a₀ K₃ η).top := by
  obtain ⟨d,F,hF,h0,hr⟩ := mem_iUnion.mp hb
  let q := actual η
  have hh : q.expect F ≤ benchmark a₀ η (Seeds.tri a₀ K₃ η).top :=
    h.usable.hilbert h.rep hF h0
  have hg : Good q := h.usable.good
  obtain ⟨h₀,h₁,h₂,_⟩ := hg.weights
  apply le_trans _ hh
  unfold Plan.expect Plan.mean Plan.L₀ Plan.L₁ Plan.L₂
  linarith only [mul_le_mul_of_nonneg_left (hr.policy q q.h q.c₀ q.b₀) h₀,
    mul_le_mul_of_nonneg_left (hr.policy q q.d q.c₁ q.bf) h₁,
    mul_le_mul_of_nonneg_left (hr.policy q q.a q.c₁ q.bf) h₂]

end Arc

end Coin.Trails
end PL01.Family
