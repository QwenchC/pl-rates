import Papers.CherryNet
import Papers.DaisyWorst
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {d : Cell} {s : Source (N+1)} {r : Profile N}
  {m : Mix N} {b : Bonus N} {i j : Ix N} {U V : Block (N+1)}
  {D H : Mat N} {x y : ℝ} {limit : ℕ}

structure Part (N : ℕ) where
  left : Run (N+1)
  loop : Loop (N+1)

def next (N : ℕ) := (Fin.ofNat (N+1) (N/2+1) : Ix N)

def minSpeed : Cell := Cell.lift (95*10^150:ℕ)
lemma minSpeed_ok : minSpeed.Holds 0.95 := by
  have he : (0.95:ℝ)=value (95*10^150:ℕ) := by norm_num [value,unit]
  rw [he]
  exact Cell.exactValue _

namespace Part
variable (c : Part N)
def whole : Run (N+1) := ⟨c.left.init,c.left.steps++[c.loop]⟩
def prior (s : Source (N+1)) := c.left.finish s.step
def block (s : Source (N+1)) := c.loop.next s.step (c.prior s).state
def charge (s : Source (N+1)) := pricesB (mid N) s.step (multB s) (c.block s)
def angle (s : Source (N+1)) :=
  c.loop.angle.len s.step (c.loop.F (c.prior s).state)
def freq := 1/c.left.init.speed
def mass (s : Source (N+1)) := rateB (multB s) (c.block s)
def scale (s : Source (N+1)) := c.loop.stretch s.step (c.prior s).state
def fits (s : Source (N+1)) :=
  allFin (fun j => c.loop.guess.active j == (decide (j=mid N) || decide (j=next N))) &&
    minSpeed.le (c.scale s) && c.left.init.speed.pos &&
    allFin (fun i => ((1:Cell)/10).le ((c.charge s).ζ i))
def actual (s : Source (N+1)) (A : Jet (Ix N)) : Profile N :=
  ⟨mid N,next N,s.delta,mult s,s.matrix,c.loop.mask,A,c.loop.h s.matrix s.delta A⟩

lemma finish (s : Source (N+1)) :
    c.whole.finish s.step=(c.prior s).advance s.step c.loop := by
  unfold whole Run.finish Run.start Course.follow
  rw [List.foldl_append]
  rfl

lemma tail (h : c.fits s=true) : c.loop.mask={mid N,next N} := by
  simp only [fits,Bool.and_eq_true] at h
  ext i
  have hv := of_all h.1.1.1 i
  rw [Loop.mask,Guess.mem,beq_iff_eq.mp hv]
  simp
end Part

lemma passes {d : Cell} (U : Course N) (M : Block N)
    (L : List (Loop N)) (a : Loop N)
    (h : Course.passes M d U (L++[a])=true) :
    Course.passes M d U L=true ∧ a.guess.shrinks (U.follow d L).g=true ∧
      a.check M d (U.follow d L).state=true := by
  induction L generalizing U with
  | nil =>
    simp only [List.nil_append,Course.passes,Bool.and_eq_true] at h
    exact ⟨rfl,h.1⟩
  | cons b bs ih =>
    rw [List.cons_append,Course.passes,Bool.and_eq_true] at h
    obtain ⟨hu,hv⟩ := ih _ h.2
    exact ⟨by rw [Course.passes,Bool.and_eq_true];exact ⟨h.1,hu⟩,hv⟩

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
