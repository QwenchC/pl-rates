import Family.Cap
/-! Stability of the upper quadratic on a segment through the new iterate. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {d r w S t j Q W R : ℝ}


def k (κ : Param) (d : ℝ) := 1+κ.m*d
def link (κ : Param) (d : ℝ) (g h : E) := k κ d • g-κ.n • h

lemma delta_support (F : Smooth E) (o : E) (W : ℝ) (x z : E) :
    delta F o W z-2*⟪errorVec F o z,x-z⟫ ≤ delta F o W x := by
  have h := (abs_le.mp (F.quadratic z (x-z))).2
  rw [add_sub_cancel] at h
  unfold delta errorVec
  rw [show x-o=(z-o)+(x-z) by abel,norm_add_sq_real,inner_sub_left]
  linarith only [h]

lemma delta_convex (F : Smooth E) (o : E) (W : ℝ) (x v : E) (ht : t ∈ Icc (0:ℝ) 1) :
    delta F o W (x+t • v) ≤ (1-t)*delta F o W x + t*delta F o W (x+v) := by
  have h := delta_support F o W x (x+t • v)
  have h' := delta_support F o W (x+v) (x+t • v)
  rw [show x-(x+t • v)=(-t) • v by module,real_inner_smul_right] at h
  rw [show x+v-(x+t • v)=(1-t) • v by module,real_inner_smul_right] at h'
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left h' ht.1]

lemma linked_value (h : Strong F κ.lower) (x u θ : E) (W : ℝ) :
    delta F (center F x u) W (x+κ.n • θ) ≤
      W-2*F.f x+‖F.g x‖^2-2*⟪F.g x,u⟫+κ.m*‖u‖^2 + κ.n*‖u-θ‖^2 := by
  have hh := h x (x+κ.n • θ)
  have hn := κ.npos
  have hl : κ.lower*κ.n= -κ.m := div_mul_cancel₀ _ hn.ne'
  rw [add_sub_cancel_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hn] at hh
  rw [delta,show x+κ.n • θ-center F x u=F.g x-u+κ.n • θ by unfold center;abel,
    norm_add_sq_real,norm_sub_sq_real (F.g x),norm_smul,Real.norm_eq_abs,abs_of_pos hn,
    real_inner_smul_right,inner_sub_left,norm_sub_sq_real u,real_inner_comm θ u,
    real_inner_comm u (F.g x)]
  have e := congrArg (fun q => q*κ.n*‖θ‖^2) hl
  have em := congrArg (fun q => q*‖u‖^2) (show κ.m+κ.n=1 by unfold Param.n;ring)
  have em' := congrArg (fun q => q*κ.n*‖θ‖^2) (show κ.m+κ.n=1 by unfold Param.n;ring)
  linarith only [hh,e,em,em']

lemma linked (h : Strong F κ.lower) (x u : E) (d : ℝ)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2) (S : ℝ) :
    let y := step F (1+d) x
    let v := link κ d (F.g x) (F.g y)
    delta F (center F x u) ((w-κ.a*S)^2/κ.a) (y+v) ≤
      gap κ (F.g x) w S u + κ.n*‖errorVec F (center F x u) y‖^2 := by
  intro y v
  let θ := -(d • F.g x)-F.g y
  have he : y+v=x+κ.n • θ := by unfold v θ y link k Param.n step;module
  have hh : errorVec F (center F x u) y = u-θ := by unfold errorVec center θ y step;module
  rw [he,hh]
  apply (linked_value h x u θ _).trans
  have ha := κ.ha
  unfold gap
  field_simp
  linarith only [hval]

def tiltWeight (κ : Param) (j t : ℝ) := max (2+(2*κ.n-1)*t) (t/j)
lemma tiltWeight_pos (κ : Param) (j : ℝ) (ht : 0 ≤ t) : 0 < tiltWeight κ j t := by
  have h := mul_nonneg (show 0 ≤ 2*κ.n-1 by linarith [κ.half]) ht
  exact lt_of_lt_of_le (show 0 < 2+(2*κ.n-1)*t by linarith only [h]) (le_max_left _ _)

structure Estimate (F : Smooth E) (κ : Param) (j : ℝ) (y v z o : E) (W R : ℝ) : Prop where
  left : ‖errorVec F o y‖^2/2 ≤ delta F o W y
  right : ‖errorVec F o z‖^2/2 ≤ delta F o W z
  base : delta F o W y ≤ R
  tilt : delta F o W y+j*(delta F o W (y+v)-κ.n*‖errorVec F o y‖^2) ≤ R

omit [CompleteSpace E] in
lemma norm_diff_sq (u v : E) : ‖u-v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
  have hh := sq_nonneg ‖u+v‖
  rw [norm_add_sq_real] at hh
  rw [norm_sub_sq_real]
  linarith only [hh]

lemma Estimate.control {v : E} (hj : 0 < j) (ht : t ∈ Icc (0:ℝ) 1)
    (h : Estimate F κ j y v (y+t • v) o W R) :
    ‖F.g (y+t • v)-F.g y-t • v‖^2 ≤ 4*tiltWeight κ j t*R := by
  have hx := h.left
  have h0 := (div_nonneg (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans hx
  have h1 := mul_le_mul_of_nonneg_right (le_max_left (2+(2*κ.n-1)*t) (t/j)) h0
  have h2 := mul_le_mul_of_nonneg_right (le_max_right (2+(2*κ.n-1)*t) (t/j))
    (sub_nonneg.mpr h.base)
  have h3 : t*(delta F o W (y+v)-κ.n*‖errorVec F o y‖^2) ≤ t/j*(R-delta F o W y) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hj]
    linarith only [mul_le_mul_of_nonneg_left h.tilt ht.1]
  have h4 := norm_diff_sq (errorVec F o (y+t • v)) (errorVec F o y)
  rw [show errorVec F o (y+t • v) - errorVec F o y=F.g (y+t • v)-F.g y-t • v by
    unfold errorVec;abel] at h4
  unfold tiltWeight
  linarith only [h4,h.right,delta_convex F o W y v ht,h1,h2,h3,hx,
    mul_le_mul_of_nonneg_left hx (mul_nonneg κ.npos.le ht.1)]

#print axioms Estimate.control
end PL01.Family
