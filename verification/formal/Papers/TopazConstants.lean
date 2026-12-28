import Papers.TopazHint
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

namespace Part
variable (c : Part N) (s : Source (N+1))

def a := c.loop.guess.bound (mid N)
def b := c.loop.guess.bound (next N)
def normFactor := c.mass s*s.step*c.freq*c.a*c.angle s
def K := 54/(s.step*(c.angle s).sq)
def A := 20+(10*c.a+c.K s*5/c.normFactor s)/c.b
def wt (i : Ix N) := (c.block s).L*(c.block s).v i
def count (g : Advice N) := tally fun i => c.wt s i/c.freq*g.propB i
def factor (g : Advice N) :=
  s.step+2*s.step*(c.angle s).sq*c.a+4*c.angle s*c.count s g
def B (g : Advice N) := 1+2*g.propB (next N)+c.K s*c.factor s g/c.b
def denominators := c.freq.pos && (s.step*(c.angle s).sq).pos && (c.normFactor s).pos && c.b.pos
variable {s : Source (N+1)} {c : Part N}
lemma five : (5:Cell).Holds 5 := by simpa using! Cell.natValue 5
lemma four : (4:Cell).Holds 4 := by simpa using! Cell.natValue 4
lemma ten : (10:Cell).Holds 10 := by simpa using! Cell.natValue 10

namespace Ready
variable (h : c.Ready s limit r)
include h
lemma norm_ok : (c.normFactor s).Holds r.normFactor :=
  (((h.rate.mul h.δ).mul h.speed).mul h.a).mul h.length

lemma K_ok (hd : c.denominators s=true) : (c.K s).Holds r.K := by
  simp only [denominators,Bool.and_eq_true] at hd
  have hf : (54:Cell).Holds 54 := by simpa using! Cell.natValue 54
  exact hf.div (h.δ.mul h.length.sq) hd.1.1.2

lemma A_ok (hd : c.denominators s=true) : (c.A s).Holds r.A := by
  have hk := h.K_ok hd
  simp only [denominators,Bool.and_eq_true] at hd
  have hf : (20:Cell).Holds 20 := by simpa using! Cell.natValue 20
  exact hf.add (((ten.mul h.a).add ((hk.mul five).div h.norm_ok hd.1.2)).div h.b hd.2)

lemma count_ok (hd : c.denominators s=true) (g : Advice N) :
    (c.count s g).Holds ((g.mix s).count r) := by
  simp only [denominators,Bool.and_eq_true] at hd
  exact tally_ok fun i =>
    (((h.ties.L.mul (h.ties.v i)).div h.speed hd.1.1.1).mul (Cell.exactValue _))

lemma B_ok (hd : c.denominators s=true) (g : Advice N) :
    (c.B s g).Holds ((g.mix s).B r) := by
  have hk := h.K_ok hd
  have hz := h.count_ok hd g
  simp only [denominators,Bool.and_eq_true] at hd
  have hf : (c.factor s g).Holds ((g.mix s).factor r) :=
    (h.δ.add (((Cell.two.mul h.δ).mul h.length.sq).mul h.a)).add
      ((four.mul h.length).mul hz)
  rw [Mix.B,←h.q]
  exact (Cell.one.add (Cell.two.mul (Cell.exactValue _))).add ((hk.mul hf).div h.b hd.2)
end Ready
end Part

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
