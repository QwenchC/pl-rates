import Papers.MirrorPolys
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ}
namespace Forms.Check
open BoxProof Plot
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def a_first := first (frac 1 2*Plot.X) (frac 7 4*Plot.Y-1)
lemma a_first_ok : a_first.OK radix := by decide +kernel

def a_second := second (frac 1 2*Plot.X) (frac 7 4*Plot.Y-1)
lemma a_second_ok : a_second.OK radix := by decide +kernel

def b_first := first (frac 1 2+frac 1 8*Plot.X) (frac 7 4*Plot.Y-1)
lemma b_first_ok : b_first.OK radix := by decide +kernel

def b_second := second (frac 1 2+frac 1 8*Plot.X) (frac 7 4*Plot.Y-1)
lemma b_second_ok : b_second.OK radix := by decide +kernel

def c_first := first (frac 5 8+frac 1 8*Plot.X) (frac 7 4*Plot.Y-1)
lemma c_first_ok : c_first.OK radix := by decide +kernel

def c_second := second (frac 5 8+frac 1 8*Plot.X) (frac 7 4*Plot.Y-1)
lemma c_second_ok : c_second.OK radix := by decide +kernel

def d_first := first (frac 3 4+frac 1 4*Plot.X) (frac 7 4*Plot.Y-1)
lemma d_first_ok : d_first.OK radix := by decide +kernel

def d_second := second (frac 3 4+frac 1 4*Plot.X) (frac 7 4*Plot.Y-1)
lemma d_second_ok : d_second.OK radix := by decide +kernel
end Forms.Check
end PL01.Family.PG.Transfer.Seed.Mirror
