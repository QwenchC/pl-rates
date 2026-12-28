import Papers.GroveSlopeChoice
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
variable {V : ℕ → Box} {W : ℕ → ℝ} {E : Expr} {ρ μ ξ : ℝ}

structure Guide where
  focus : Expr
  target : Expr
  auto : Bool
  fn : System
  need : Claim

structure Proof where
  fix : Supply
  rule : Choice
  parts : List Part

def Guide.values (J : Guide) (W : ℕ → ℝ) (a b : ℝ) (i : ℕ) (t : ℝ) :=
  (J.fn i).real (plug W t a b)

def Guide.okay (J : Guide) (W : ℕ → ℝ) :=
  ∃ a,(J.auto=true → Balanced J.target W a) ∧ (J.auto=false → 0≤a) ∧
    ∀ b∈Icc 0 (J.focus.real W), ∀ s∈Icc (0:ℝ) 1, J.need.read (J.values W a b) s

def Guide.item (J : Guide) (A : Grid) (V : ℕ → Box) (X Y : Box) (i : ℕ) (p : Part) :=
  let L := plug V (along A i p.stop) X Y
  J.need.test A (fun k => check A p.hints L (J.fn k)) (decide (i=0))

def Guide.eval (J : Guide) (A : Grid) (V : ℕ → Box) (p : Proof) :=
  let X := choice A J.target V J.auto p.rule
  let Y := hull A (check A p.fix V J.focus)
  valid A J.target V J.auto p.rule && splitTest (J.item A V X Y) 0 p.parts

def Guide.verify (J : Guide) (A : Grid) (D : Patch B) (p : Proof) :=
  J.eval A (halfInput A D) p

lemma Guide.one (J : Guide) (H : Flat A z V W) (S : Zone A z)
    (ha : Holds A z X (fun _ => μ)) (hb : Holds A z Y (fun _ => ξ))
    {p : Part} (hi : J.item A V X Y i p=true) (ht : |t|≤1) :
    J.need.read (J.values W μ ξ) (band i p.stop t) := by
  let b := unit (offset i p.stop)
  let h := unit (radius i p.stop)
  let U := plug V (along A i p.stop) X Y
  have hr (k : ℕ) : Holds A z (check A p.hints U (J.fn k))
      (fun t => J.values W μ ξ k (b+h*t)) :=
    checked S _ p.hints (W:=fun t => plug W (band i p.stop t) μ ξ)
      (H.plug_in (S.along i p.stop) ha hb)
  apply Claim.sound (f:=J.values W μ ξ) (b:=b) (h:=h) (zero:=decide (i=0)) hr _ ht _ hi
  intro he
  simp only [decide_eq_true_eq] at he
  simp [b,offset,he,unit]

lemma Guide.sound (J : Guide) (H : Flat A z V W) (S : Zone A z)
    {p : Proof} (hp : J.eval A V p=true) : J.okay W := by
  simp only [Guide.eval,Bool.and_eq_true] at hp
  obtain ⟨a,ha,h₁,h₂⟩ := H.slope S _ hp.1
  refine ⟨a,h₁,h₂,?_⟩
  intro b hb s hs
  have h₀ : s∈Icc (atTick 0) 1 := by simpa [atTick]
  obtain ⟨j,p',hj,t,ht,rfl⟩ := splitTest.cover hp.2 h₀ (by decide)
  exact J.one H S ha ((H.expr S p.fix J.focus).hull S hb) hj ht

lemma Guide.accept (J : Guide) (H : Adapt A B) (h : 2≤A.n) (hb : A.bits<192)
    (ht : D.Tested P) (hs : |s|≤1/2) {p : Proof} (hp : J.verify A D p=true) :
    J.okay (args (D.time s) (D.root P s)) :=
  J.sound (H.half_input h hb ht hs) (H.zone h hb hs) hp

end PL01.Family.TwoQuery.Slate.Plane
