import Papers.FlumeLimit
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean Micro
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open Finset
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}

def baseNorm (b : ℝ) := √((1-b)^2*X^2+b^2*Y^2)
lemma min_norm (b : ℝ) : 1≤baseNorm b := by
  have hx : 4≤X^2 := by
    have hh : 4≤M := by rw [M];linarith only [Growth.Wl]
    nlinarith only [ca₂,au,hh,sq_nonneg X]
  have hy : 4≤Y^2 := by rw [y₂,M];linarith only [Growth.Wl]
  rw [baseNorm,Real.le_sqrt zero_le_one (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg (1-b)),
    mul_le_mul_of_nonneg_left hy (sq_nonneg b),sq_nonneg (2*b-1)]

lemma left_norm (b : ℝ) : (1-b)*X≤baseNorm b := by
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

def headVal (D : Deck) (b : ℝ) :=
  X*((1-b)*D.S.data.Xc*X+b*D.S.c*Y)
def bill (q r : ℝ) := q^2/(2*W)+r
def reading (D : Deck) (ρ : D.Id → ℝ) (q r : ℝ) :=
  D.headVal (D.b₀ ρ)-D.Pbar ρ/a+q*D.Rbar ρ+D.b₀ ρ*bill q r

lemma head_cost (h : Prob ρ) :
    -(D.S.c*X*baseNorm (D.b₀ ρ)) ≤ D.headVal (D.b₀ ρ) := by
  have hx := D.S.valid.disk
  have hu : -D.S.c≤D.S.data.Xc := neg_le.mp (le_of_sq_le_sq
    (by rw [neg_sq];linarith only [hx,sq_nonneg D.S.data.U]) D.S.cp)
  have hl := D.avg_weight h
  have hc := D.S.cp
  have hp := xp
  have hy := yp
  rw [headVal]
  linarith only [mul_le_mul_of_nonneg_right (left_norm (D.b₀ ρ)) (mul_nonneg hc hp.le),
    mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr hl.2) (sq_nonneg X)),
    mul_nonneg (mul_nonneg (mul_nonneg hp.le hl.1) hc) hy.le]

structure Box (D : Deck) where
  bound : ℝ
  pos : 0<bound
  radii : ∀ i,|D.R₀ i|≤bound
  benefit : ∀ i,|D.addP i|≤bound

lemma boxed (D : Deck) : Nonempty (Box D) := by
  obtain ⟨b,hb⟩ := (finite_range (fun i => max |D.R₀ i| |D.addP i|)).bddAbove
  exact ⟨max b 1,zero_lt_one.trans_le (le_max_right _ _),
    fun i => ((le_max_left _ _).trans (hb (mem_range_self i))).trans (le_max_left _ _),
    fun i => ((le_max_right _ _).trans (hb (mem_range_self i))).trans (le_max_left _ _)⟩

lemma bound_sum {f : D.Id → ℝ} (h : Prob ρ) (hf : ∀ i,|f i|≤b) :
    |avg ρ (fun i => D.weight i*f i)|≤D.b₀ ρ*b := by
  rw [b₀,avg,avg,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [←mul_assoc,abs_mul,abs_of_nonneg (mul_nonneg (h.pos i) (D.weight_mem i).1)]
  exact mul_le_mul_of_nonneg_left (hf i) (mul_nonneg (h.pos _) (D.weight_mem i).1)
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
