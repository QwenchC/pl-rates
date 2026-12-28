import Papers.TopazClear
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

def verify (s : Source (N+1)) (c : Part N) (g : Advice N) (limit lo cap gap : ℕ) :=
  c.fits s && g.regular s c && (g.number s c limit).le (Cell.lift cap) &&
    (g.number s c limit+Cell.lift gap).le (Cell.lift lo)
def risk (g : Advice N) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : Smooth E) :=
  (loss F (g.rounded true)+loss F (g.rounded false))/2
def Claim (s : Source (N+1)) (g : Advice N) (cap gap : ℝ) :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Smooth E), ConvexPL s.p F → F.f 0=1 →
      risk g F ≤ cap ∧ risk g F+gap < worst s

theorem post {c : Part N} {g : Advice N} {lo cap gap : ℕ}
    (hs : s.Verified) (hn : 2 ≤ N) (ht : upperOK s c.whole limit=true)
    (hl : value lo < worst s) (hv : verify s c g limit lo cap gap=true) :
    Claim s g (value cap) (value gap) := by
  simp only [verify,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hc,ha⟩,hb⟩,hd⟩ := hv
  obtain ⟨r,hr⟩ := Part.start hs hn hc ht
  obtain ⟨h,hv⟩ := g.clear hr ha
  intro E _ _ _ F hf h₀
  rw [hr.condition] at hf
  have he := h.total hr.base hf h₀
  exact ⟨he.trans (hv.le (Cell.exactValue _) hb),(add_le_add he le_rfl).trans_lt
    (((hv.add (Cell.exactValue _)).le (Cell.exactValue _) hd).trans_lt hl)⟩

universe u
lemma Claim.less {g : Advice N} {cap low high : ℝ} (h : Claim.{u} s g cap high)
    (hl : low ≤ high) : Claim.{u} s g cap low := by
  intro E _ _ _ F hf h₀
  obtain ⟨ha,hb⟩ := h F hf h₀
  exact ⟨ha,(add_le_add le_rfl hl).trans_lt hb⟩

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
