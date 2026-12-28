import Papers.TopazTarget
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

def tolerance := value (2*10^98:ℕ)
def tolB := Cell.lift (2*10^98:ℕ)
lemma tol_ok : tolB.Holds tolerance := Cell.exactValue _
lemma tol_pos : 0 ≤ tolerance := by unfold tolerance value; positivity

def within (U V : Block (N+1)) :=
  allFin fun i => allFin fun j => if j < i then
    (absoluteB (U i j-V i j)).le tolB else true
lemma within_ok (h : enclose U D) (k : enclose V H) (hv : within U V=true) :
    Close D H tolerance := by
  intro i j hj
  have hh := of_all (of_all hv i) j
  rw [ite_eq_left hj] at hh
  exact (absolute_ok ((h i j).sub (k i j))).le tol_ok hh

namespace Advice
variable (g : Advice N) (s : Source (N+1)) (c : Part N)
def regular :=
  g.domain && c.denominators s && g.guard s c &&
    modest (g.proposal s true) && modest (g.proposal s false) &&
    modest (encodedB (N:=N) g.up) && modest (encodedB (N:=N) g.down) &&
    within (g.proposal s true) (encodedB g.up) &&
    within (g.proposal s false) (encodedB g.down)
def number (limit : ℕ) := Cell.lift limit+g.fee s c/2-s.step.sq*g.gain s c+
    tolB*5*(radiusB N).sq
variable {s : Source (N+1)} {c : Part N}

lemma clear (h : c.Ready s limit r) (hv : g.regular s c=true) :
    Authorized r (g.mix s) g.bonus tolerance (g.rounded true) (g.rounded false) ∧
    (g.number s c limit).Holds (net r (g.mix s) g.bonus tolerance (value limit)) := by
  simp only [regular,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := hv
  obtain ⟨hd,he⟩ := g.proposals h.p s
  obtain ⟨hg,hq⟩ := g.guard_ok h hb hc
  refine ⟨⟨h.good,g.valid ha h.p s,hg,modest_ok hd h₁,modest_ok he h₂,
    modest_ok (encoded_ok (N:=N) g.up) h₃,modest_ok (encoded_ok (N:=N) g.down) h₄,tol_pos,
    within_ok hd (encoded_ok g.up) h₅,within_ok he (encoded_ok g.down) h₆⟩,?_⟩
  exact (((Cell.exactValue _).add ((g.fee_ok h).div Cell.two rfl)).sub
    (h.δ.sq.mul hq)).add ((tol_ok.mul Part.five).mul (Accounts.radius_ok N).sq)
end Advice

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
