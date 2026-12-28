import Papers.MirrorEval
import Papers.MirrorBits
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ}
namespace Forms
open BoxProof Plot
set_option maxHeartbeats 2000000

lemma box_a (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    0≤first (1/2*x) (7/4*y-1) ∧ 0≤ second (1/2*x) (7/4*y-1) := by
  have hz : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  constructor
  · apply Polys.closed Check.a_first_ok (F:=fun x y _ => first (1/2*x) (7/4*y-1)) _ hx hy hz
    · fun_prop
    intro x y z
    norm_num [Check.a_first,eval_first,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval]
  · apply Polys.closed Check.a_second_ok (F:=fun x y _ => second (1/2*x) (7/4*y-1)) _ hx hy hz
    · fun_prop
    intro x y z
    norm_num [Check.a_second,eval_second,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval]

lemma box_b (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    0≤first (1/2+1/8*x) (7/4*y-1) ∧ 0≤ second (1/2+1/8*x) (7/4*y-1) := by
  have hz : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  constructor
  · apply Polys.closed Check.b_first_ok (F:=fun x y _ => first (1/2+1/8*x) (7/4*y-1)) _ hx hy hz
    · fun_prop
    intro x y z
    norm_num [Check.b_first,eval_first,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval]
  · apply Polys.closed Check.b_second_ok (F:=fun x y _ => second (1/2+1/8*x) (7/4*y-1)) _ hx hy hz
    · fun_prop
    intro x y z
    norm_num [Check.b_second,eval_second,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval]

lemma box_c (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    0≤first (5/8+1/8*x) (7/4*y-1) ∧ 0≤ second (5/8+1/8*x) (7/4*y-1) := by
  have hz : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  constructor
  · apply Polys.closed Check.c_first_ok (F:=fun x y _ => first (5/8+1/8*x) (7/4*y-1)) _ hx hy hz
    · fun_prop
    intro x y z
    norm_num [Check.c_first,eval_first,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval]
  · apply Polys.closed Check.c_second_ok (F:=fun x y _ => second (5/8+1/8*x) (7/4*y-1)) _ hx hy hz
    · fun_prop
    intro x y z
    norm_num [Check.c_second,eval_second,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval]

lemma box_d (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    0≤first (3/4+1/4*x) (7/4*y-1) ∧ 0≤ second (3/4+1/4*x) (7/4*y-1) := by
  have hz : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  constructor
  · apply Polys.closed Check.d_first_ok (F:=fun x y _ => first (3/4+1/4*x) (7/4*y-1)) _ hx hy hz
    · fun_prop
    intro x y z
    norm_num [Check.d_first,eval_first,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval]
  · apply Polys.closed Check.d_second_ok (F:=fun x y _ => second (3/4+1/4*x) (7/4*y-1)) _ hx hy hz
    · fun_prop
    intro x y z
    norm_num [Check.d_second,eval_second,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval]

theorem cover (hg : 0≤g) (hu : g≤1) (hl : -1≤ℓ) (hh : ℓ≤3/4) :
    0≤first g ℓ ∧ 0≤ second g ℓ := by
  have hy : 4/7*(ℓ+1)∈Icc (0:ℝ) 1 := by constructor <;> linarith
  have he : 7/4*(4/7*(ℓ+1))-1=ℓ := by ring
  by_cases h0 : g≤1/2
  · have h := box_a (x:=2*g) (by constructor <;> linarith) hy
    rwa [he,show 1/2*(2*g)=g by ring] at h
  by_cases h1 : g≤5/8
  · have h := box_b (x:=8*g-4) (by constructor <;> linarith) hy
    rwa [he,show 1/2+1/8*(8*g-4)=g by ring] at h
  by_cases h2 : g≤3/4
  · have h := box_c (x:=8*g-5) (by constructor <;> linarith) hy
    rwa [he,show 5/8+1/8*(8*g-5)=g by ring] at h
  · have h := box_d (x:=4*g-3) (by constructor <;> linarith) hy
    rwa [he,show 3/4+1/4*(4*g-3)=g by ring] at h

end Forms
end PL01.Family.PG.Transfer.Seed.Mirror
