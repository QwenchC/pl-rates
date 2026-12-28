import Papers.OpalConstant
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

def inputsOnly (i : ℕ) := Expr.arg (i+1)
lemma inputs_value (A : Grid) (x : ℝ) (V : Point A) (i : Fin A.n) :
    (inputsOnly i.val).real (args x V)=V i := by
  change Slate.extend V i.val=_
  exact extend_fin _ _

variable {p q : Pin} {K : ℕ → ℕ} {V : ℝ → Point A}
theorem same_center (H : E.Tested F) (hc : constantCheck E K=true) (hp : p.inner E=true)
    (hq : q.inner E=true) (hx : x∈Icc p.val q.val)
    {v w : Point A} (hv : central A K v) (hw : central A K w)
    (sv : F.real A.n x v=0) (sw : F.real A.n x w=0) : v=w :=
  let ht := Pin.tube H hp hq hx
  (H.central_root hc ht hv sv).trans (H.central_root hc ht hw sw).symm

theorem raw_center (H : D.Tested F) (hi : intervalOK D p q=true)
    (hx : x∈Icc p.val q.val)
    (he : V x=D.branch F x) (hu : mapOK D D.hints inputsOnly p K A.n=true) :
    central A K (V x) := by
  intro i
  rw [he,← inputs_value A x (D.branch F x) i]
  exact map_ok H hi hx hu i.val i.isLt

def transfer (J : Grid) (G : System) (x : ℝ) (v : Point A) : Point J :=
  fun i => (G i.val).real (args x v)

theorem move_center {G : System} {J : Grid} {O : Supply} (H : D.Tested F)
    (hi : intervalOK D p q=true) (hx : x∈Icc p.val q.val)
    (he : V x=D.branch F x) (hu : mapOK D O G p K J.n=true)
    (ha : A.unit=J.unit) :
    central J K (transfer J G x (V x)) := by
  intro i
  rw [he]
  have h := map_ok H hi hx hu i.val i.isLt
  rw [Grid.real,ha] at h
  exact h

end PL01.Family.TwoQuery.Slate
