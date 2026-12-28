import Papers.BloomEquations
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Upper.Jacobian
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

def point : Vec := ![c^2/2,c,c^2,c,1,c^2/2]

lemma point_eq : point=path 0 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := Start.solution
  funext i
  fin_cases i
  · exact h₀.symm
  · exact h₁.symm
  · exact h₂.symm
  · exact h₃.symm
  · exact h₄.symm
  · exact h₅.symm

def original : Vec → Vec := system.real cfg.n 0

lemma value (v : Vec) (h : Values ⟨0,v⟩) : original v=slice v := by
  unfold original System.real Expr.real
  rw [← numeric_eq]
  funext i
  fin_cases i
  · exact h.r0
  · exact h.r1
  · exact h.r2
  · exact h.r3
  · exact h.r4
  · exact h.r5

lemma local_eq : original =ᶠ[𝓝 point] slice := by
  have h := pos
  have hc (i : Fin 6) (hi : 0<point i) : ∀ᶠ v in 𝓝 point, 0<v i :=
    continuousAt_const.eventually_lt (continuous_apply i).continuousAt hi
  filter_upwards [hc 0 (show 0<c^2/2 by positivity),hc 1 h,hc 2 (sq_pos_of_pos h),
    hc 4 (show (0:ℝ)<1 by norm_num)] with v hx hb hz hk
  exact value v ⟨rfl,hx,hb,hz,hk⟩

lemma smooth : DifferentiableAt ℝ slice point := by
  have hb : point 1≠0 := pos.ne'
  have hk : point 4≠0 := one_ne_zero
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [slice] <;> fun_prop (disch:=first | assumption | exact mul_ne_zero hk hb)

lemma original_smooth : DifferentiableAt ℝ original point := smooth.congr_of_eventuallyEq local_eq

end PL01.Family.TwoQuery.Slate.Upper.Jacobian
