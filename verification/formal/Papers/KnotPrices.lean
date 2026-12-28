import Papers.PlaneAxes
/-! Reference polygon and a strict perturbation after deleting one wall. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.PlaneTest
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c T K h ε δ r d x y : ℝ} {i j k n : ℕ}
namespace Ladder

def long (b : ℝ) (i : ℕ) : ℝ := -b^2*i*(i-1:ℝ)*(2*i-1:ℝ)/12
def lat (b : ℝ) (i : ℕ) : ℝ := b*i*(i-1:ℝ)/2
def level (b : ℝ) (i : ℕ) := long b i + 2*b*i*lat b i

lemma long_next (b : ℝ) (i : ℕ) : long b (i+1)-long b i= -(b*i)^2/2 := by
  unfold long;push_cast;ring
lemma lat_next (b : ℝ) (i : ℕ) : lat b (i+1)-lat b i=b*i := by
  unfold lat;push_cast;ring

lemma nonnegative (b : ℝ) (i : ℕ) : 0 ≤ level b i := by
  cases i with
  | zero => simp [level,long,lat]
  | succ i =>
    have he : level b (i+1)=b^2*(i+1:ℝ)*i*(10*i+11:ℝ)/12 := by
      unfold level long lat;push_cast;ring
    rw [he];positivity

def reserve (n j i : ℕ) : ℝ := if j < i then n*(n+2:ℝ)/i else 0
def pool (n j i : ℕ) : ℝ := reserve n j i-(i+1:ℝ)
def q (b : ℝ) (n j i : ℕ) := if i<n then (reserve n j (i+1)-reserve n j i)/b else 0
def p (b : ℝ) (n j i : ℕ) := pool n j i-b*(i-1:ℝ)*q b n j i

lemma end_pool (hj : j < n) : pool n j n=1 := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.zero_lt_of_lt hj
  rw [pool,reserve,ite_eq_left hj];field_simp;ring

lemma start (b : ℝ) (hn : 0<n) (hj : 0<j) : p b n j 0= -1 ∧ q b n j 0=0 := by
  have hh : ¬j<1 := by omega
  simp [p,q,pool,reserve,hn,hh]

lemma finish (b : ℝ) (hj : j < n) : p b n j n=1 ∧ q b n j n=0 := by
  simp [p,q,end_pool hj]

lemma tally (n j i : ℕ) : (i:ℝ)*reserve n j i=if j < i then n*(n+2:ℝ) else 0 := by
  unfold reserve
  split
  · next h =>
    have hn : (0:ℝ) < i := by exact_mod_cast Nat.zero_lt_of_lt h
    field_simp
  simp

lemma difference (hb : 0<b) (hi : i<n) (j : ℕ) :
    p b n j (i+1)-p b n j i+b*i*(q b n j (i+1)-q b n j i)= -1 := by
  have e : q b n j i*b=reserve n j (i+1)-reserve n j i := by
    rw [q,ite_eq_left hi,div_mul_cancel₀ _ hb.ne']
  unfold p pool;push_cast
  linarith only [e]

lemma room (hb : 0<b) (hi : i<n) (he : i≠j) :
    p b n j i+2*b*i*q b n j i= -(i+1:ℝ) := by
  have e : q b n j i*b=reserve n j (i+1)-reserve n j i := by
    rw [q,ite_eq_left hi,div_mul_cancel₀ _ hb.ne']
  have he' : ↑(i+1:ℕ)*reserve n j (i+1)=(i:ℝ)*reserve n j i := by
    rw [tally,tally];split_ifs <;> first | rfl | omega
  push_cast at he'
  unfold p pool
  linarith only [he',congrArg (fun t => ((i:ℝ)+1)*t) e]

end Ladder
end PL01.Family.Interp.PlaneTest
