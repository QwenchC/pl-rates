import Papers.AsterAlphaHeld
import Papers.AsterBetaHeld
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual

/-- The reference shape at a fixed p. On the endpoint-only first path, s is the
actual truncation parameter κ of §3, so that L = α. The factor g is then zero.
The three remaining matrix equations are imposed separately. -/
structure Fit where
  a : ℝ
  R : ℝ
  r : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  k : ℝ
  V : ℝ
  b : ℝ
  o : ℝ
  ρ : ℝ
  w : ℝ
  τ : ℝ
  s : ℝ
  L : ℝ
  t : ℝ
  l : ℝ
  α : ℝ
  β : ℝ
  u : ℝ
  g : ℝ
  γ : ℝ
  j : ℝ
  q : ℝ
  Q : ℝ
  d : ℝ
  pos : 0<a
  first : West x y z k V ρ s L α R
  next : EastLaw x y z k V b o w τ t l β r u γ j
  steep : 0<k
  last : 0<α
  before : s<1/z
  choose : (g=0 ∧ L=α) ∨ g=y/k
  clear : g*s=0 ∨ R^2/2-q=f₂ z ρ s L α
  mass : u*g*s/z+u*(γ/z^2+j)=1
  merit_eq : merit a R r d x y (f₀ x L α)=0
  safe : 0≤R^2/2-q-f₂ z ρ s L α
  q_eq : q=r^2/2-j₂ b l β
  d_eq : offset a R r d x (j₀ o w τ t b l β)=0
  d_pos : 0<d
  ratio : Q=(2*q-a*z^2)/(a+R^2)
  tilt_eq : Q=if g=0 then u*(1-x) else u*g*L*α

namespace Fit
variable (X : Fit)
def A := pairA X.x X.y X.z X.k X.ρ X.s X.u X.g
def N := tailA X.x X.y X.z X.k X.s X.L X.α X.u X.g
def B := pairB X.x X.b X.z X.o X.w X.τ X.t X.u X.γ
def J := tailB X.x X.b X.z X.o X.t X.l X.β X.u X.γ
def X₀ := leg₀ X.k X.ρ X.s X.L X.V
def X₁ := leg₁ X.x X.y X.b X.z X.o X.w X.t X.l X.V
def F₀ := f₀ X.x X.L X.α
def F₂ := f₂ X.z X.ρ X.s X.L X.α
def J₀ := j₀ X.o X.w X.τ X.t X.b X.l X.β
def J₂ := j₂ X.b X.l X.β
def T := X.next.law X.pos
lemma gain : 0<X.u := X.next.gain
lemma hy : 0<X.y := X.first.pos
lemma hz : 0<X.z := X.first.height
lemma hR : 0<X.R := X.first.depth.trans_le X.first.run.order
lemma hr : 0<X.r := X.first.depth.trans_le X.next.run.order
lemma active (h : X.g≠0) : WestLaw X.x X.y X.z X.k X.V X.ρ X.s X.L X.α X.R X.u X.g :=
  ⟨X.first,X.steep,X.last,X.gain,by rw [← X.next.bs];exact X.next.diff,X.before,
    X.choose.resolve_left (fun he => h he.1)⟩
def P : Law X.a :=
  if h : X.g=0 then atomLaw X.pos X.gain else (X.active h).law X.pos
lemma P_active (h : X.g≠0) : X.P=(X.active h).law X.pos := by rw [P,dite_eq_right h]
lemma P_atom (h : X.g=0) : X.P=atomLaw X.pos X.gain := by rw [P,dite_eq_left h]
lemma zero (h : X.g=0) : X.F₀=0 := by
  have e : X.L=X.α := (X.choose.resolve_right
    (fun hu => (div_pos X.hy X.steep).ne' (hu.symm.trans h))).2
  rw [F₀,f₀,e,gap_same,mul_zero]
lemma needs : Needs X.a X.R X.r X.d X.x X.y X.q X.F₀ X.F₂ X.J₀ X.J₂ :=
  ⟨X.merit_eq.ge,X.safe,by rw [X.q_eq,J₂,sub_sub_cancel,sub_self],X.d_eq.ge⟩
end Fit

end PL01.Family.TwoQuery.Pattern
