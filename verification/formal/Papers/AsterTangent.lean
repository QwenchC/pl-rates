import Papers.AsterRelative
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

open Interp Planar
variable {Y Z' : ℝ → Space}
namespace Fit
def due (X : Fit) (r d x y F₀ F₂ J₀ J₂ : ℝ) :=
  X.P.U 1*merit X.a X.R r d x y F₀+
  X.P.U 2*slack X.a X.R X.q F₂+
  X.T.U 0*offset X.a X.R r d x J₀+
  X.T.U 2*slack X.a r X.q J₂

theorem Stationary.tangent {X : Fit} (H : X.Stationary)
    (A₀ : First x y X.z X.R F₀ F₂ Y) (A₁ : Second x y X.z r J₀ J₂ Z') (d : ℝ) :
    (d-X.d)*(X.u*x-X.u*X.x)+X.due r d x y F₀ F₂ J₀ J₂≤0 := by
  let u := -(1+d)-X.out*x-X.adj
  let v := -X.out*y
  let G := table X.a X.R r (1+d) x y X.z X.radius u v
  let Y₀ := track X.a X.R tip₀ Y
  let Y₁ := track X.a r (tip₁ d x y) Z'
  have he₀ : (G 0).rest=Planar.cost X.a X.R := tableE 0
  have he₁ : (G 1).rest=Planar.cost X.a r := tableE 1
  have h₀ : Travel X.a (G 0) (fun t => Y₀ (t*X.R)) := by
    apply travel_rescale X.pos X.hR.le he₀ _ (A₀.run.fast X.pos tip₀)
    rw [track_tip]
    exact tableY.1.symm
  have h₁ : Travel X.a (G 1) (fun t => Y₁ (t*r)) := by
    apply travel_rescale X.pos A₁.run.order he₁ _ (A₁.run.fast X.pos (tip₁ d x y))
    rw [track_tip]
    exact tableY.2.1.symm
  have hq : (G 2).val=X.Q*(G 0).val := by
    change Planar.cost X.a X.radius+‖X.z • ax 2‖^2/2=X.Q*(Planar.cost X.a X.R+‖ax 0‖^2/2)
    rw [norm_smul,Real.norm_eq_abs,axis_norm,mul_one,sq_abs,axis_norm,one_pow]
    exact H.terminal.symm
  have ho : ⟪(G 0).g,(G 2).g⟫=0 := by
    change ⟪ax 0,X.z • ax 2⟫=0
    rw [EuclideanSpace.basisFun_inner]
    simp [ax]
  have hh := H.certificate.tangent X.pos (table_probe X.a X.R r X.d x y X.z X.radius d X.out X.adj)
    h₀ h₁ hq (axis_norm 0) ho
    ![0,merit X.a X.R r d x y F₀,slack X.a X.R X.q F₂]
    ![offset X.a X.R r d x J₀,0,slack X.a r X.q J₂] rfl rfl
  have hl : ∀ t∈Icc (0:ℝ) 1,∀ j,![0,merit X.a X.R r d x y F₀,slack X.a X.R X.q F₂] j≤
      Gauge.slack G (G 0).rest (fun u => Y₀ (u*X.R)) j t := by
    intro t ht j
    rw [he₀]
    dsimp only [G]
    rw [slack_rescale]
    exact A₀.margins X.pos H.cost_final d r
      ⟨mul_nonneg ht.1 X.hR.le,mul_le_of_le_one_left X.hR.le ht.2⟩ j
  have hr : ∀ t∈Icc (0:ℝ) 1,∀ j,![offset X.a X.R r d x J₀,0,slack X.a r X.q J₂] j≤
      Gauge.slack G (G 1).rest (fun u => Y₁ (u*r)) j t := by
    intro t ht j
    rw [he₁]
    dsimp only [G]
    rw [slack_rescale]
    exact A₁.margins X.pos H.cost_final d X.R
      ⟨mul_nonneg ht.1 A₁.run.order,mul_le_of_le_one_left A₁.run.order ht.2⟩ j
  have hb := hh hl hr
  have eq : ⟪(G 0).g,(G 1).g⟫=x := by
    change ⟪ax 0,x • ax 0+y • ax 1⟫=x
    rw [EuclideanSpace.basisFun_inner]
    simp [ax]
  change (d-X.d)*(X.P.U 1*⟪(G 0).g,(G 1).g⟫-X.T.U 0)+
    X.P.U 1*merit X.a X.R r d x y F₀+X.P.U 2*slack X.a X.R X.q F₂+
    X.T.U 0*offset X.a X.R r d x J₀+X.T.U 2*slack X.a r X.q J₂≤0 at hb
  rw [eq] at hb
  rw [X.u₁,X.v₀] at hb
  rw [due,X.u₁,X.v₀]; linarith
end Fit

end PL01.Family.TwoQuery.Pattern
