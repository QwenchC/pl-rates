import Papers.FixedScene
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

def baseline (N : ℕ) := 2*weight N^2
def coarse (N : ℕ) := baseline N*(1+2*high N^2)
lemma coarse_nn (N : ℕ) : 0 ≤ coarse N := by unfold coarse baseline;positivity

lemma coarse_scalar (hd : δ ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) b) :
    baseline N-baseline N*(1+2*b)*δ ≤
      baseline N*((1-δ^2*a/2)*(1-δ)-δ*b) := by
  rw [mul_assoc (baseline N),←mul_one_sub]
  apply mul_le_mul_of_nonneg_left _ (by unfold baseline;positivity)
  have hv := mul_le_mul_of_nonneg_left ha.2 (sq_nonneg δ)
  have hu := ha.1.trans ha.2
  have hs := mul_le_mul_of_nonneg_right hd.2 (mul_nonneg hd.1 hu)
  have ht := mul_nonneg (pow_nonneg hd.1 3) ha.1
  linarith only [hs,ht,hv,mul_nonneg hd.1 hu]

namespace Scene
variable (m : Scene F N δ)
include m

lemma cost_floor (ht : Tested F 0 Z (weight N) (weight N*high N^2)) :
    baseline N-coarse N*δ ≤ ‖Z‖^2 := by
  have hp := m.hp
  have hw : 0 ≤ weight N := by linarith only [weight_bound m.len]
  have he := weighted m.law hp one_pos (by linarith only [m.unitRange]) hw ht
  rw [credit,real_inner_self_eq_norm_sq,mul_sub (δ^2),m.norm] at he
  apply le_trans (coarse_scalar (N:=N) ⟨hp.le,m.unitRange⟩
    (a:=‖negGrad F 0‖^2) (b:=high N^2) ⟨sq_nonneg _,pow_le_pow_left₀
      (norm_nonneg _) m.at_zero 2⟩)
  unfold baseline
  linarith only [he]

lemma basic {A : Table} (ha : Narrow N A) :
    baseline N-coarse N*δ ≤ ‖center N (gradients F A)‖^2 :=
  m.cost_floor (collects m.len (site F A) (fun _ hi => fees F (m.size ha hi).1))

lemma shifted (hi : i ≤ N) (hy : ‖y‖ ≤ high N) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    baseline N-coarse N*δ ≤ ‖whole F N+t • (negGrad F y-gp F N i)‖^2 :=
  m.cost_floor (exchanges m.len (loc F N) (fun _ hj => fees F (m.size (narrow N) hj).1)
    hi ht (fees F hy))

lemma bank : bills F (loc F N) N ≤ coarse N*δ ∧
    ‖whole F N‖^2 ≤ baseline N ∧
    baseline N-(F.f 0-output F (ideal N) N) ≤ coarse N*δ := by
  have hb := m.ref
  have hh := m.basic (narrow N)
  have hp := bills_pos m.supports (site F (ideal N)) N
  unfold costly at hb
  unfold baseline at *
  unfold whole loc gp
  refine ⟨?_,?_,?_⟩ <;> linarith only [reference m.len F,hb,hh,hp]

lemma adjacent (hi : i<N) : fee F (loc F N i) (loc F N (i+1)) ≤ coarse N*δ :=
  (paid m.supports (loc F N) hi).trans m.bank.1

end Scene

end Coin.Fixed
end PL01.Family
