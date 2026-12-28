import Papers.FixedHeight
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

variable {N : ℕ} {G H M T S : ℕ → E}

variable {o : ℕ}

variable {s : ℕ}
variable {d : ℝ}

lemma last_estimate (hδ : 0 ≤ δ) (hv : 0<t) (hδt : δ ≤ t) (ht : δ*t ≤ 1)
    (h : 1-δ^2*levelLoss N ≤ a) :
    baseline N-meshError N*δ*t ≤ 2*weight N^2*a*(1-δ*t)-
      2*weight N*δ*(weight N*(error N*t^2))/t := by
  have he : 2*weight N*δ*(weight N*(error N*t^2))/t=baseline N*error N*δ*t := by
    unfold baseline;field_simp
  rw [he,show 2*weight N^2=baseline N from rfl]
  have hz : 1-(1+levelLoss N)*δ*t ≤ a*(1-δ*t) := by
    have hp := level_nn N
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht),
      mul_le_mul_of_nonneg_left hδt (mul_nonneg hδ hp),mul_nonneg (pow_nonneg hδ 3)
        (mul_nonneg hp hv.le)]
  unfold meshError
  linarith only [mul_le_mul_of_nonneg_left hz (by unfold baseline; positivity :
    0 ≤ baseline N)]

namespace Scene
variable (m : Scene F N δ)
include m

theorem dense (h : Grid δ r k) (run : Done F N k (schedule N)) :
    baseline N-meshError N*δ*r^(chi N/2) ≤ ‖whole F N‖^2 := by
  let v := r^(chi N/2)
  obtain ⟨hv,ht,he,hs⟩ := final_power m.hn h
  have hx := m.err.trans he
  have hu : δ*v ≤ 1 := (mul_le_of_le_one_right m.hp.le ht).trans m.unitRange
  have hw : 0 ≤ weight N := by linarith only [weight_bound m.len]
  have hb := collects m.len (loc F N) (fun _ hj => m.collapse h run hj)
  rw [←hs] at hb
  exact (last_estimate m.hp.le hv hx hu m.depth_bound).trans (weighted m.law m.hp hv hu hw hb)

theorem resolution (h : Grid δ r k) (run : Done F N k (schedule N)) :
    output F (ideal N) N ≤ F.f 0-baseline N+meshError N*δ*r^(chi N/2) := by
  have hs := m.dense h run
  unfold whole gp at hs
  linarith only [hs,reference m.len F,bills_pos m.supports (site F (ideal N)) N]

end Scene

end Coin.Fixed
end PL01.Family
