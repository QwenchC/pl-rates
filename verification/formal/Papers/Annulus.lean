import Papers.Join
/-! On the outer annulus both the incoming and outgoing comparisons are strict. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap
open Remote Remote.Tilt
namespace Window
variable (D : Window p ℓ H Q θ) (T : Tilt Four Plane)

def insideRadius := |D.rad|+H*D.r
lemma inner_pos : 0 < D.insideRadius := add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos D.hH D.pos)

def left (b : ℝ) (v : Four) := exp (-b)^2*D.f T (exp b • v)
def leftG (b : ℝ) (v : Four) := exp (-b) • D.g T (exp b • v)
def right (b δ : ℝ) (v : Four) := D.a*(T.adapted 3 b).fn D.A δ v
def rightG (b δ : ℝ) (v : Four) := D.a • (T.adapted 3 b).gr D.A δ v

lemma agrees (hb : 0 < b) (hd : 0 < δ) (hs : δ*log (1+(D.insideRadius+6)^2)<1/8)
    (v : Four) (h : D.insideRadius < ‖v‖) (h' : ‖v‖ < D.insideRadius+6) :
    D.left T b v=D.right T b δ v := by
  have h1 : D.rad < ‖exp b • v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    apply lt_of_lt_of_le _ (le_mul_of_one_le_left (norm_nonneg _) (one_le_exp hb.le))
    exact (le_trans (le_abs_self _) (le_add_of_nonneg_right (mul_pos D.hH D.pos).le)).trans_lt h
  have ht := plateau hd hs h'.le
  simp only [left,right,Motion.fn,Motion.value,Tilt.adapted,ht,Tilt.weight,carried,mul_one,
    D.exterior T _ h1,map_smul,smul_apply]
  ring

lemma right_start (hb : 0 < b) (δ : ℝ) {v : Four} (hp : T.P v=0) (ho : ⟪T.u,v⟫=0) :
    exp (-b)^2*D.cost < D.right T b δ v := by
  let t := ramp 3 (slow δ v)
  have h0 : T.carried b t v=0 := by simp [carried,T.mix_at,hp,ho]
  change _ < D.a*(Tilt.weight b t*D.A.f (T.carried b t v))
  rw [h0,mul_left_comm]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (weight_min hb (ramp_le _ _)) D.outer_start
    D.start.le (by unfold Tilt.weight;positivity)

lemma right_end (hb : 0 < b) (δ : ℝ) (he : T.e=D.e) {v : Four} (hp : T.P v=0) :
    Q*(exp (-b)^2*D.cost) < D.right T b δ v := by
  let t := ramp 3 (slow δ v)
  have h0 : ∃ r : ℝ, T.carried b t v=r • D.e := by
    refine ⟨exp (b*t)*(sin (Tilt.angle t)*⟪T.u,v⟫),?_⟩
    simp [carried,T.mix_at,hp,smul_smul,he]
  obtain ⟨r,hr⟩ := h0
  change _ < D.a*(Tilt.weight b t*D.A.f (T.carried b t v))
  rw [hr,mul_left_comm D.a,mul_left_comm Q]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (weight_min hb (ramp_le _ _)) (D.outer_line r)
    (mul_pos D.hQ.1 D.start).le (by unfold Tilt.weight;positivity)

lemma right_off (b : ℝ) (hd : 0 < δ) {v : Four} (h : Remote.radius δ ≤ ‖v‖) :
    D.right T b δ v=D.a*D.A.f (T.P v) ∧
      D.rightG T b δ v=D.a • adjoint T.P (D.A.g (T.P v)) := by
  obtain ⟨h1,h2⟩ := slow_off hd h
  simp [right,rightG,Motion.fn,Motion.gr,Motion.value,Motion.field,h1,h2,Tilt.adapted,ramp_zero,
    Tilt.weight,carried,T.mix_zero]

end Window
end PL01.Family.Ties
