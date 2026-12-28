import Papers.TopazResult
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {d : Cell} {s : Source (N+1)} {r : Profile N}
  {i j : Ix N} {U V : Block (N+1)}
  {D H : Mat N} {x y : ℝ} {limit : ℕ}

def prepareLast (a : Run (N+1)) (h : a.steps ≠ []) : Part N :=
  ⟨⟨a.init,a.steps.dropLast⟩,a.steps.getLast h⟩

lemma reset (a : Run (N+1)) (h : a.steps ≠ []) : (prepareLast a h).whole=a := by
  simp only [prepareLast,Part.whole,List.dropLast_append_getLast]

theorem certify {a : Run (N+1)} {g : Advice N} {lo cap gap : ℕ}
    (hs : s.Verified) (hn : 2 ≤ N) (ht : upperOK s a limit=true) (h : a.steps ≠ [])
    (hl : value lo < worst s) (hv : verify s (prepareLast a h) g limit lo cap gap=true) :
    Claim s g (value cap) (value gap) :=
  post hs hn (by rw [reset];exact ht) hl hv

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
