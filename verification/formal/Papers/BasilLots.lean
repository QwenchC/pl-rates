import Papers.RoofSharp
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval.Uniform
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Trails
variable {q : Plan} {j : Jet} {a K η p : ℝ}

namespace Tables
open Coin.Fixed Oracle.Ill
variable {N k : ℕ}
def α (j : ℕ) := ((8:ℝ)*25^j+2)⁻¹
def χ (N : ℕ) :=
  (∏ j ∈ Finset.range (N-1),α (j+1)^(N-(j+1)))*(∏ j ∈ Finset.range (N-2),α (j+1))
def g (p : ℝ) := √(p/(1-p))
def mesh (p : ℝ) (k : ℕ) := max (√(g p)) ((2:ℝ)⁻¹^k)
def tables (N k : ℕ) := 2+N*(N+1)+k*(N*(N-1)/2+(N-2))

lemma exponent (N : ℕ) : Fixed.chi N=χ N := by
  have he (j : ℕ) : Fixed.power j=α j := by
    unfold Fixed.power Fixed.den α
    push_cast
    rw [one_div]
    congr 1
    ring
  simp only [Fixed.chi,triangle,once,χ,he]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [show N-1-j=N-(j+1) by omega]

lemma size (h : 2 ≤ N) (k : ℕ) : budget N k=tables N k := by
  rw [budget,tables,copies,show N*(N-1)/2+N-2=N*(N-1)/2+(N-2) by omega]

theorem uniform (h : 2 ≤ N) (hp : 0 < p) (hs : p ≤ 1/17) (k : ℕ) :
    1-2*Fixed.weight N^2*(g p)^2 ≤ Roof.random p N ∧
    Roof.random p N ≤ Wm p N (tables N k) ∧
    Wm p N (tables N k) ≤
      1-2*Fixed.weight N^2*(g p)^2+meshError N*(g p)^3*(mesh p k)^(χ N/2) := by
  have ht : 0 < 1-p := by linarith
  have hd : 0 < g p := Real.sqrt_pos.mpr (div_pos hp ht)
  have he : g p^2=p/(1-p) := Real.sq_sqrt (by positivity)
  have hu : g p ≤ 1/4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [he,div_le_iff₀ ht]
    linarith only [hs]
  have hr : p=g p^2/(1+g p^2) := by rw [he];field_simp;ring
  have hv := Roof.lots h hd hu hr (Roof.mesh hd hu k)
  rw [size h k,top,exponent] at hv
  rw [mesh,inv_pow,←one_div]
  exact hv
end Tables

end PL01.Family.Coin.Seeds.Interval.Uniform
