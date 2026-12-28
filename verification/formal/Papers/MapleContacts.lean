import Papers.MapleEntry
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {P : Node} {F : ℝ → Node}
namespace Along
variable (H : X.Root) (N : Along X F)
include H N

lemma o_line : 2*X.o*rate F Node.o= -(2*X.x*rate F Node.x*(1/X.B)+X.x^2*swing F) := by
  have hd := ((N.dx.pow 2).mul (N.dInv H)).const_sub 1
  have he := ((N.do' H).pow 2).unique (hd.congr_of_eventuallyEq
    (show (fun t => (F t).o^2) =ᶠ[𝓝 0] (fun t => 1-(F t).x^2*(1/(F t).B)) from
      (N.near H).mono fun _ hu => hu.o2))
  simpa [Pi.pow_apply,N.root,Seed.o H,Seed.x,Seed.B] using he

lemma tau_line : rate F Node.o*X.τ+X.o*rate F Node.τ=
    -(rate F Node.x*(1/X.B)+X.x*swing F) := by
  have hd := (N.dx.mul (N.dInv H)).const_sub 1
  have he := ((N.do' H).mul (N.dτ H)).unique (hd.congr_of_eventuallyEq
    (show (fun t => (F t).o*(F t).τ) =ᶠ[𝓝 0] (fun t => 1-(F t).x*(1/(F t).B)) from
      (N.near H).mono fun _ hu => hu.τo))
  simpa [N.root,Seed.o H,Seed.τ H,Seed.x,Seed.B] using he

lemma transfer : X.β*endRate F=m₀ X.b X.l X.β*rate F (fun P => P.l X.z)/X.l+
    m₂ X.b X.l X.β*swing F/2 := by
  have he := Variation.gap_slope (s:=0) (v₁:=fun u => (F u).b)
    (f₁:=fun u => (F u).l X.z) (f₂:=fun u => (F u).β) (N.good H).b (N.good H).l
    (N.db H) (N.dl H) N.dβ (N.dBase H) (N.dEnd H)
  have hg := (N.dCost H).unique he
  simp only [N.root,Seed.β,Seed.b H,Seed.l H] at hg
  have hl := H.last
  field_simp at hg ⊢
  linarith
end Along

end PL01.Family.TwoQuery.Slate.Motion
