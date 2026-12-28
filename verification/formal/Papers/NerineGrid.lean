import Papers.NerineMean
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}

def edge (n i : ℕ) := (i : ℝ)/n
def center (n i : ℕ) := ((i : ℝ)+1/2)/n

lemma center_mem (hi : i < n) : center n i ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  have he : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  exact ⟨by unfold center; positivity, (div_le_iff₀ hp).mpr (by linarith only [he])⟩

lemma center_avg (hn : 0 < n) : avg n (center n) = (1:ℝ)/2 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let f (j : ℕ) := (j : ℝ)^2/(2*n)
  have he : ∀ j, center n j = f (j+1)-f j := by
    intro j
    simp only [center,f,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [avg,smul_eq_mul]
  simp only [he]
  rw [Finset.sum_range_sub f]
  simp only [f,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),
    zero_div,sub_zero]
  field_simp

def diam (q : Plan) := 2*(q.a-q.d)
def inc (q : Plan) (s : ℝ) := q.d+diam q*s
def point (q : Plan) (A : E) (s : ℝ) := (1+inc q s) • A

lemma point_zero (q : Plan) (A : E) : point q A 0=q.siteT A := by
  simp [point,inc,Plan.siteT]

lemma point_sub (q : Plan) (A : E) (s t : ℝ) :
    point q A s-point q A t=(diam q*(s-t)) • A := by
  unfold point inc
  module

lemma distance {s t : ℝ} (hd : 0 ≤ diam q) (A : E)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖point q A s-point q A t‖ ≤ diam q*‖A‖ := by
  rw [point_sub,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hd]
  have he : |s-t| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd he) (norm_nonneg _)

lemma inc_avg (hn : 0 < n) (q : Plan) :
    avg n (fun i => inc q (center n i))=q.a := by
  simp only [inc,avg_add,avg_const hn,avg_mul,center_avg hn,diam]
  ring

end PL01.Family.Coin.Seeds.Interval
