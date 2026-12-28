import Papers.SlateVerdict
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

/-- Untrusted compression layer. The decoded natural numbers are still
validated as arbitrary candidate coefficients by the dyadic checker. -/
def spreadWords (fromBits toBits : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => spreadWords fromBits toBits x n+
      (((x >>> (fromBits*n)) &&& ((1<<<fromBits)-1)) <<< (toBits*n))

def Grid.unpack (A : Grid) (n w s x : ℕ) :=
  let d := A.d
  let y := spreadWords w 512 x (n*d)
  let z := spreadWords (512*d) (1024*d) y n
  A.bias n+(z<<< s)-(A.low n<<<(w-1+s))

def Grid.raw (A : Grid) (x : ℕ) := A.unpack 1 144 0 x
def Grid.load (A : Grid) (x y : ℕ) : Guess :=
  ⟨A.raw x,A.unpack A.n 144 0 y⟩

end PL01.Family.TwoQuery.Slate
