import Papers.GroveReuse
import Papers.GroveTangent
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Set Filter Metric
open scoped Topology
variable {B : Grid} {D : Patch B} {P : System} {s t u : ℝ}
  {M N : ℂ → ℂ} {v w : ℝ → ℝ} {e : Expr}

structure Zone (A : Grid) (z : ℂ) : Prop extends Room A where
  hz : ‖z‖≤1
  long : 2≤A.n
  bits_lt : A.bits<192

def Holds (A : Grid) (z : ℂ) (X : Box) (v : ℝ → ℝ) := ∃ M, X.ok=true → Disk A z X M v

lemma Holds.disk (h : Holds A z X v) (he : X.ok=true) : ∃ M,Disk A z X M v :=
  ⟨h.choose,h.choose_spec he⟩
lemma Holds.constant (S : Zone A z) (h : ∀ x,‖x‖≤1 → Safe A z x X (s:ℂ)) :
    Holds A z X (fun _ => s) :=
  ⟨fun _ => s,fun he => ⟨S.toRoom,S.hz,fun _ _ => differentiableAt_const _,fun _ _ => rfl,
    fun x hx => h x hx he⟩⟩

def Zone.frame (S : Zone A z) (hx : ‖x‖≤1) : Frame A where
  z := z
  u := x
  t := x
  real := x=(x.re:ℂ)
  dom := ⟨S.toRoom,S.hz,hx⟩

lemma Holds.link (S : Zone A z) (h : Holds A z X v) (hx : ‖x‖≤1) :
    Link (S.frame hx) X h.choose (v x.re) := by
  intro he
  have d := h.choose_spec he
  exact ⟨d.fits x hx,d.analytic _ hx,fun hr =>
    (congrArg h.choose (show x=(x.re:ℂ) from hr)).trans
      (d.onReal _ ((Complex.abs_re_le_norm _).trans hx))⟩

lemma Holds.lift (S : Zone A z) (h : ∀ x,∀ hx : ‖x‖≤1,Link (S.frame hx) X M (v x.re)) :
    Holds A z X v := by
  refine ⟨M,fun he => ⟨S.toRoom,S.hz,fun x hx => (h x hx he).2.1,?_,
    fun x hx => (h x hx he).1⟩⟩
  intro a ha
  have hi := (h (a:ℂ) (by simpa using ha) he).2.2
    (show (a:ℂ)=((a:ℂ).re:ℂ) by simp)
  simpa using! hi

theorem checked (S : Zone A z) (e : Expr) (G : Supply) {V : ℕ → Box} {W : ℝ → ℕ → ℝ}
    (h : ∀ i,Holds A z (V i) (fun t => W t i)) :
    Holds A z (check A G V e) (fun t => e.real (W t)) := by
  let U := fun x i => (h i).choose x
  apply Holds.lift (M:=fun t => e.curve G (U t)) S
  intro x hx
  exact check_link e G (W:=U) (R:=W x.re) (fun i => (h i).link S hx)
lemma Holds.add (S : Zone A z) (hv : Holds A z X v) (hw : Holds A z Y w) :
    Holds A z (Plane.add A X Y) (fun t => v t+w t) :=
  Holds.lift (M:=fun t => hv.choose t+hw.choose t) S
    (fun _ hx => (hv.link S hx).add (hw.link S hx))
lemma Holds.sub (S : Zone A z) (hv : Holds A z X v) (hw : Holds A z Y w) :
    Holds A z (Plane.sub A X Y) (fun t => v t-w t) :=
  Holds.lift (M:=fun t => hv.choose t-hw.choose t) S
    (fun _ hx => (hv.link S hx).sub (hw.link S hx))
lemma Holds.mul (S : Zone A z) (hv : Holds A z X v) (hw : Holds A z Y w) :
    Holds A z (Plane.mul A X Y) (fun t => v t*w t) :=
  Holds.lift (M:=fun t => hv.choose t*hw.choose t) S
    (fun _ hx => (hv.link S hx).mul (hw.link S hx))

end PL01.Family.TwoQuery.Slate.Plane
