import Papers.AcornRun
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

variable {V : ℕ → Pack} {H : Hints} {e : Expr} {W : ℝ → ℕ → ℝ}

theorem sound (H : Hints) (e : Expr)
    (hw : ∀ i,Along (fun t => W t i) (V i).value) :
    (run H V e).Realizes (fun t => e.real (W t)) := by
  unfold run Expr.real
  induction e with
  | arg i => exact fun _ => hw i
  | con m n =>
    change (Result.rational m n).Realizes (fun _ => (m:ℝ)/n)
    simp only [Result.Realizes,Result.rational,decide_eq_true_eq]
    intro hp
    rw [Pack.ratio_ok m n hp]
    exact Along.scalar _
  | qtr =>
    change (Result.plain Pack.angle).Realizes (fun _ => Real.arctan 1)
    simp only [Result.Realizes,Result.plain,Pack.angle_ok]
    exact fun _ => Along.scalar _
  | add x y hx hy => exact hx.add hy
  | sub x y hx hy => exact hx.sub hy
  | mul x y hx hy => exact hx.mul hy
  | quot j x y hx hy => exact hx.div hy (H j)
  | root j x hx => exact hx.root (H j)
  | arc j x hx => exact hx.arc
  | phi j x hx => exact hx.phi

def proves (H : Hints) (V : ℕ → Pack) (e : Expr) (Q : Pack) :=
  let v := run H V e
  v.ok && v.data.same Q
theorem proved {Q : Pack} (hw : ∀ i,Along (fun t => W t i) (V i).value)
    (he : proves H V e Q=true) :
    Along (fun t => e.real (W t)) Q.value := by
  simp only [proves,Bool.and_eq_true] at he
  rw [← Pack.equal he.2]
  exact sound H e hw he.1

end PL01.Family.TwoQuery.Slate.Expansion
