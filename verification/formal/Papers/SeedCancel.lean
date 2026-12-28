import Papers.SeedJet
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Seeds
variable {q : Plan} {c : Core} {G : ℝ}

variable {j : Jet}
namespace Scales
variable (s : Scales q c G j)
include s

lemma width : q.width=q.t*(-j.d₁) := by rw [Plan.width,s.d];ring
lemma ra : q.pureTerm G-c.aa=q.t^3*j.aa := by
  rw [Plan.pureTerm,Jet.aa,s.aa,s.w,s.s];ring
lemma rp : q.ap-c.ap=q.t^2*j.ap q := by
  rw [Plan.ap,Jet.ap,Jet.cross,Plan.μ,s.ap,s.w,s.s,s.M,s.d,s.u,s.u₁,s.b];ring
lemma rb : q.bp-c.bp=q.t^2*j.bp q := by
  rw [Plan.bp,Jet.bp,Jet.cross,Plan.μ,s.bp,s.w,s.s,s.M,s.v,s.v₁,s.u,s.b];ring
lemma rc : q.cp=q.t^2*j.cp q := by
  rw [Plan.cp,Jet.cp,s.prob,s.b,s.b₁,s.M]
  linear_combination s.cp₀+q.t*s.cp₁
lemma rha : q.ah-c.ah=q.t^2*j.ah q := by
  rw [Plan.ah,Jet.ah,s.ah,s.β,s.s,s.u];ring
lemma rhb : q.bh=q.t^2*j.bh q := by
  rw [Plan.bh,Jet.bh,s.β,s.s,s.v,s.u]
  linear_combination q.t*s.bh
lemma rhc : q.ch=q.t^2*j.ch := by
  rw [Plan.ch,Jet.ch,s.β,s.b]
  linear_combination q.t*s.ch
lemma rhp : q.ph=q.t*j.ph q := by
  rw [Plan.ph,Jet.ph,s.β];ring
lemma rhh : q.hh=q.t*j.hh q := by
  rw [Plan.hh,Jet.hh,s.β];ring
lemma rpp : q.pp-(1-q.a)/2=q.t*j.pp q := by
  rw [Plan.pp,Jet.pp,Plan.μ,s.M,s.w,s.b]
  linear_combination s.pp

end Scales

end PL01.Family.Coin.Seeds
