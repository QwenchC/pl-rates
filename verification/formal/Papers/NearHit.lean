import Papers.Joined
/-! After scaling, the near minimizer has exactly the prescribed trial step. -/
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

lemma scaled_step (b : ℝ) : exp b * (H*D.mag b) = H*D.r := by
  rw [mag,exp_neg]
  have := exp_pos b
  field_simp

lemma near_hit (hb : 0 < b) (δ : ℝ) (he : T.e=D.e) :
    D.val T b δ ((H*D.mag b) • T.u) = Q*(exp (-b)^2*D.cost) := by
  have h : ‖(H*D.mag b) • T.u‖ ≤ D.insideRadius+3 := by
    rw [norm_smul,T.hu,mul_one,Real.norm_eq_abs,abs_of_pos (mul_pos D.hH (D.mag_pos _))]
    exact (D.reach hb δ).1.le
  rw [val,joinAt,ite_eq_left h,left,smul_smul,D.scaled_step,(D.leave T he).1]
  ring

lemma near_strict (hb : 0 < b) (δ : ℝ) (he : T.e=D.e) (ht : t ≠ H*D.mag b) :
    Q*(exp (-b)^2*D.cost) < D.val T b δ (t • T.u) := by
  unfold val joinAt
  split_ifs
  · rw [left,smul_smul,mul_left_comm Q]
    have h : exp b*t ≠ H*D.r := by
      rw [← D.scaled_step b]
      exact fun he => ht (mul_left_cancel₀ (exp_pos _).ne' he)
    exact mul_lt_mul_of_pos_left ((D.leave T he).2 _ h) (sq_pos_of_pos (exp_pos _))
  exact D.right_end T hb δ he (by rw [map_smul,T.zero,smul_zero])

end Window

structure Walk (D : Window p ℓ H Q θ) (q : ℝ) where
  rate : q∈Ioo (0:ℝ) 1
  cap : q≤Q
  speed : ℕ → ℝ
  pos : ∀ i, 0 < speed i
  good : ∀ i, Local p ℓ 1 (D.val (rotate i D.unit) (Remote.height q i) (speed i))
    (D.vec (rotate i D.unit) (Remote.height q i) (speed i))

lemma Window.under (D : Window p ℓ H Q θ) (hq : 0<q) (hQ : q≤Q) :
    Nonempty (Walk D q) := by
  have hr : q∈Ioo (0:ℝ) 1 := ⟨hq,hQ.trans_lt D.hQ.2⟩
  choose speed h1 h2 using fun i => D.find (rotate i D.unit) (ht_pos hr i)
  exact ⟨hr,hQ,speed,h1,h2⟩

lemma Window.build (D : Window p ℓ H Q θ) : Nonempty (Walk D Q) := D.under D.hQ.1 le_rfl

end PL01.Family.Ties
