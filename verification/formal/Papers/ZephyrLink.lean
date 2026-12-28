import Papers.ZephyrInput
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Profit
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
variable {A : Grid} {D : Patch A} {F : System} {e : Expr}
  {x y t s : ℝ} {z : ℂ} {V : ℝ → Point A} {P : List Rule}
variable {E : Patch (solo A)}
namespace Partner
variable (H : Partner D E) (G : D.Tested F)
include H G

lemma sound (hz : ‖z‖<1) (he : (observe D E e).ok=true) :
    Encloses A z (Slate.extend (D.correction F z)) (observe D E e) (analytic D F E e z) ∧
    DifferentiableAt ℂ (analytic D F E e) z ∧
    (∀ s : ℝ,z=s → analytic D F E e z=(evaluate (D.branch F) e (D.time s):ℂ)) := by
  have hc := (G.tube.analytic hz).differentiableAt
  let L : Visit A := ⟨G.size,z,id,D.correction F,z.re,D.cReal F z.re,hz.le,
    (G.small_correction hz.le).trans (by norm_num),differentiableAt_id,hc⟩
  let U := fun t => addRoot (args (D.localTime t) (D.analyticRoot F t))
    (E.analyticRoot scalar t (zero A))
  let R := addRoot (args (D.time z.re) (D.root F z.re)) (baseline (D.time z.re))
  have hl (i : ℕ) : Link L.atPoint (addRoot D.input (charge E) i)
      (fun t => U t i) (R i) := by
    by_cases hi : i=7
    · simp only [U,R,addRoot,hi,ite_true]
      exact H.supply rfl hz (fun hr => hr.1)
    simp only [U,R,addRoot,hi,ite_false]
    exact L.input D i
  have h := e.link D.hints (W:=U) (R:=R) hl he
  refine ⟨h.1,h.2.1,?_⟩
  rintro u rfl
  have hs : |u|≤1 := by simpa using hz.le
  have hr : L.atPoint.real := ⟨by simp [L],by
    simp only [L,Complex.ofReal_re]
    exact G.stays hs⟩
  rw [evaluate,numeric_eq,Patch.branch,G.coord_time]
  exact h.2.2 hr
end Partner

end PL01.Family.TwoQuery.Slate.Profit
