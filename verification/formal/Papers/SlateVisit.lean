import Papers.SlatePatch
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

structure Visit (A : Grid) where
  sm : A.Small
  t : ℂ
  p : ℂ → ℂ
  u : ℂ → State A
  s : ℝ
  v : Point A
  bp : ‖p t‖≤1
  bu : ‖u t‖≤1
  hp : DifferentiableAt ℂ p t
  hu : DifferentiableAt ℂ u t

namespace Visit
variable (V : Visit A) (D : Patch A)

def atPoint : Frame A where
  z := V.p V.t
  u := Slate.extend (V.u V.t)
  t := V.t
  real := V.p V.t=V.s ∧ V.u V.t=lift V.v
  sm := V.sm
  dom := ⟨V.bp,fun i _ => (norm_ext _ i).trans V.bu⟩

lemma clock : Link V.atPoint A.clock V.p V.s :=
  fun h => ⟨V.sm.clock _ _ h,V.hp,fun he => he.1⟩
lemma time : Link V.atPoint D.timeJet (fun z => D.localTime (V.p z)) (D.time V.s) :=
  (V.atPoint.fixed D.mid).add ((V.atPoint.fixed D.width).mul V.clock)
lemma axis (i : Fin A.n) : Link V.atPoint (A.axis i.val) (fun z => V.u z i) (V.v i) := by
  intro h
  have he := V.sm.axis (V.p V.t) (Slate.extend (V.u V.t)) i.val h
  rw [extend_fin] at he
  exact ⟨he,differentiableAt_pi.mp V.hu _,fun hx => congrFun hx.2 i⟩
lemma adjust (i : Fin A.n) : Link V.atPoint (D.adjust i.val)
    (fun z => (D.r:ℂ)*V.u z i) (D.r*V.v i) :=
  (V.atPoint.fixed D.delta).mul (V.axis i)
lemma base (i : Fin A.n) : Link V.atPoint (A.base (D.pred i.val) 0)
    (fun z => D.main (V.p z) i) (D.main V.s i).re :=
  V.atPoint.predict _ (t:=V.s) rfl V.hp (fun he => he.1)
lemma position (i : Fin A.n) :
    Link V.atPoint (A.add (A.base (D.pred i.val) 0) (D.adjust i.val))
    (fun z => D.point (V.p z) (V.u z) i) (D.realPoint V.s V.v i) :=
  (V.base D i).add (V.adjust D i)

lemma input (i : ℕ) : Link V.atPoint (D.input i)
    (fun z => args (D.localTime (V.p z)) (D.point (V.p z) (V.u z)) i)
    (args (D.time V.s) (D.realPoint V.s V.v) i) := by
  cases i with
  | zero => exact V.time D
  | succ i =>
    by_cases hi : i<A.n
    · simp only [Patch.input,args,Slate.extend,hi,dite_true,ite_true]
      exact V.position D ⟨i,hi⟩
    simp only [Patch.input,args,Slate.extend,hi,dite_false,ite_false]
    simpa only [Nat.cast_zero] using V.atPoint.nat 0
lemma runEq (F : System) (i : Fin A.n) :
    Link V.atPoint (D.runEq F i.val) (fun z => D.residual F (V.p z) (V.u z) i)
      (F.real A.n (D.time V.s) (D.realPoint V.s V.v) i) :=
  (F i.val).link D.hints (V.input D)
end Visit

end PL01.Family.TwoQuery.Slate
