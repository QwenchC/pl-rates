import Family.FirstBand
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] 
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}


variable (B : Sector E)
def Q (x : E) := x-B.g x
def psi (x : E) := ‖x‖^2/2-B.f x
def debt (x : E) := psi B x-‖Q B x‖^2/2
def load (ℓ : ℝ) (x : E) := ‖x‖^2/2+(1-ℓ)*(psi B x-⟪Q B x,x⟫)

lemma Q_zero : Q B 0=0 := by simp [Q,B.grad]
lemma psi_zero : psi B 0=0 := by simp [psi,B.val]
lemma debt_zero : debt B 0=0 := by rw [debt,Q_zero,psi_zero];simp

lemma interp (x y : E) :
    0 ≤ debt B y-debt B x-⟪Q B x,B.g y-B.g x⟫ := by
  simp only [debt,psi,Q,norm_sub_sq_real,inner_sub_left,inner_sub_right,real_inner_self_eq_norm_sq]
  have h := B.interp x y
  rw [inner_sub_right,norm_sub_sq_real] at h
  rw [real_inner_comm x (B.g y),real_inner_comm y (B.g y)] at h
  linarith only [h]

lemma debt_nn (x : E) : 0≤debt B x := by
  simpa [Q_zero,debt_zero] using interp B 0 x

lemma credit_nn (x : E) : 0≤⟪B.g x,Q B x⟫-debt B x := by
  have h := interp B x 0
  rw [debt_zero,B.grad,zero_sub,zero_sub,inner_neg_right,real_inner_comm] at h
  linarith

lemma psi_upper (x y : E) :
    psi B y ≤ psi B x+⟪Q B x,y-x⟫+‖y-x‖^2/2 := by
  have h := B.interp y x
  have e := norm_add_sq_real x (y-x)
  rw [add_sub_cancel] at e
  rw [psi,psi,Q,inner_sub_left]
  linarith only [e,h,sq_nonneg ‖B.g y-B.g x‖]

lemma psi_lower (x y : E) :
    psi B x+⟪Q B x,y-x⟫+‖Q B y-Q B x‖^2/2 ≤ psi B y := by
  have j := norm_sub_sq_real (Q B y) (Q B x)
  have h2 := real_inner_comm (Q B x) (Q B y)
  have h4 := interp B x y
  rw [show B.g y-B.g x=(y-x)-(Q B y-Q B x) by unfold Q;abel,inner_sub_right,
    inner_sub_right (𝕜:=ℝ) (Q B x) (Q B y) (Q B x),real_inner_self_eq_norm_sq,debt,debt] at h4
  linarith only [h4,j,h2]

lemma q_lip : LipschitzWith 1 (Q B) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm_sub]
  nlinarith only [psi_upper B y x,psi_lower B y x,norm_nonneg (Q B x-Q B y),norm_nonneg (x-y)]

lemma psi_cont : Continuous (psi B) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : Continuous (fun y => psi B x+⟪Q B x,y-x⟫) := by fun_prop
  have h' : Continuous (fun y => psi B x+⟪Q B x,y-x⟫+‖y-x‖^2/2) := by fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.continuousAt (x:=x) |>.tendsto)
    (by simpa using h'.continuousAt (x:=x) |>.tendsto) ?_ (psi_upper B x)
  intro y
  linarith only [psi_lower B x y,sq_nonneg ‖Q B y-Q B x‖]
lemma load_cont (ℓ : ℝ) : Continuous (load B ℓ) :=
  ((continuous_id.norm.pow 2).div_const 2).add
    (continuous_const.mul ((psi_cont B).sub ((q_lip B).continuous.inner continuous_id)))
end PL01.Family.PG.Action
