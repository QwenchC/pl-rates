import Papers.NerineOutput
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}
variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

def flux (q : Plan) (F : Smooth E) (A B : E) (s : ℝ) :=
  F.f (point q A s)-F.f (q.siteB A)+⟪B,point q A s-q.siteB A⟫

lemma flux_eq {s : ℝ} {R : E} (hb : negGrad F (q.siteB A)=B)
    (hs : negGrad F (point q A s)=B+R) :
    flux q F A B s=fee F (point q A s) (q.siteB A)+‖R‖^2/2 := by
  simp only [flux,fee,credit,hs,hb,←real_inner_self_eq_norm_sq,inner_add_left,
    inner_add_right,inner_sub_right,real_inner_comm R B]
  ring

lemma flux_step {s : ℝ} {R : E} (hs : negGrad F (point q A s)=B+R) (t : ℝ) :
    |flux q F A B t-flux q F A B s+diam q*(t-s)*⟪A,R⟫| ≤
      (diam q*(t-s))^2*‖A‖^2/2 := by
  have h := quadratic F (point q A s) (point q A t)
  have he : F.g (point q A s)= -(B+R) := by rw [←hs,negGrad,neg_neg]
  rw [he,inner_neg_left,inner_add_left,point_sub,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm A R,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  convert h using 2
  have hi := congrArg (fun Y => ⟪B,Y⟫) (point_sub q A t s)
  simp only [inner_sub_right,real_inner_smul_right] at hi
  simp only [flux,inner_sub_right]
  linarith only [hi]

lemma flux_cell (i : ℕ) {R : E} (hs : negGrad F (point q A (center n i))=B+R) :
    flux q F A B (edge n (i+1))-flux q F A B (edge n i) ≤
      (diam q/(2*n))^2*‖A‖^2-(diam q/n)*⟪A,R⟫ := by
  have hr := (abs_le.mp (flux_step hs (edge n (i+1)))).2
  have hl := (abs_le.mp (flux_step hs (edge n i))).1
  rw [show diam q*(edge n (i+1)-center n i)=diam q/(2*n) by
      simp only [edge,center,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_inv_rev]
      ring] at hr
  rw [show diam q*(edge n i-center n i)= -(diam q/(2*n)) by
      simp only [edge,center,div_eq_mul_inv,mul_inv_rev]
      ring] at hl
  simp only [div_eq_mul_inv,mul_inv_rev] at hl hr ⊢
  linarith only [hl,hr]

end PL01.Family.Coin.Seeds.Interval
