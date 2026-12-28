import Papers.TopazFrame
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

namespace Part
variable {c : Part N}
structure Ready (c : Part N) (s : Source (N+1)) (limit : ℕ) (r : Profile N) : Prop where
  good : r.Good
  p : mid N=r.p
  q : next N=r.q
  condition : s.p=r.δ^2/(1+r.δ^2)
  δ : s.step.Holds r.δ
  length : (c.angle s).Holds r.h
  a : (c.loop.guess.bound (mid N)).Holds r.a
  b : (c.loop.guess.bound (next N)).Holds r.b
  speed : c.freq.Holds r.ω
  rate : (c.mass s).Holds r.rate
  ties : Tied (c.block s) r.last
  weights : (c.charge s).Correct (prices r.p r.δ r.price r.last)
  base : endpoint r.δ r.price r.last+
    residual (prices r.p r.δ r.price r.last) s.table 0 ≤ value limit

lemma start (hs : s.Verified) (hn : 2 ≤ N)
    (hc : c.fits s=true) (hr : upperOK s c.whole limit=true) : ∃ r, c.Ready s limit r := by
  have hT := c.tail hc
  simp only [fits,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨_,hv⟩,hw⟩,hz⟩ := hc
  simp only [upperOK,c.finish,Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hp,_⟩,hd⟩,hu⟩ := hr
  rw [Run.passed,Bool.and_eq_true] at hp
  have hy := passes (d:=s.step) c.left.start s.block c.left.steps c.loop hp.2
  have hl : c.left.passed s.block s.step=true := Bool.and_eq_true_iff.mpr ⟨hp.1,hy.1⟩
  obtain ⟨h₀,A,ha,ht⟩ := Run.valid hs.base s.original hs.hd hs.hδ hl
  have hL := Loop.valid hy.2.2 hs.base s.original hs.hd hs.hδ (ha.tp hs.hd).le ht
  have hh := (c.loop.angle.range hL.angle.good hs.hd hL.leg.axis.fp).1
  have hsub : c.loop.mask ⊆ (c.prior s).g.mask := Guess.subset _ _ hy.2.1
  have hS := Route.step ha hsub hh.le hL.leg
  have he : Tied (c.block s) (c.loop.toJet s.matrix s.delta A) := hL.step ht
  obtain ⟨g,hg⟩ := make hs (by omega) he ⟨_,_,hS,h₀.positive⟩ hd
  have hq : (next N).val=(mid N).val+1 := by
    unfold next mid
    simp only [Fin.ofNat,Nat.mod_eq_of_lt (by omega : N/2+1 < N+1)]
  have hv₀ : (c.loop.guess.good s.block)=true := by
    have hw₀ := hy.2.2
    simp only [Loop.check,Bool.and_eq_true] at hw₀
    exact hw₀.1.1.1.1.1
  have hj := Guess.bounds hs.base s.original hv₀
  refine ⟨c.actual s A,⟨hg,⟨_,ha,hsub⟩,h₀.positive,hh,hL.leg,
    minSpeed_ok.le hL.stretch hv,?_,hq,hT,?_⟩,rfl,rfl,hs.p,hs.hδ,hL.angle.duration,
    hj (mid N),hj (next N),Cell.one.div h₀.speed hw,g.rate,he,g.bounds,
    (g.end_ok.add (g.bounds.fee s.increments (zero_ok N))).le (Cell.exactValue _) hu⟩
  · change 0 < N/2
    omega
  intro i
  have ten : (10:Cell).Holds 10 := by simpa using! Cell.natValue 10
  exact (Cell.one.div ten rfl).le (g.bounds.ζ i) (of_all hz i)
end Part

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
