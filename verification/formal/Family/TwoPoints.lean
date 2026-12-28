import Family.SmallHit
/-! An elementary two-point improvement for every permitted lower curvature. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}

lemma narrow {D C A : ℝ} (hd : 0 < d) (hD : 0 < D) (hA : 0 < A) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ t : ℝ, d*θ*C*t-D*t^2 ≤ d*θ*A/4 := by
  let θ := D*A/(D*A+d*C^2)
  have ht : 0 < θ := by unfold θ;positivity
  have ht' : θ ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)
  have he : θ*(D*A+d*C^2)=D*A := div_mul_cancel₀ _ (by positivity)
  refine ⟨θ,ht,ht',?_⟩
  intro t
  apply le_of_mul_le_mul_left _ hD
  linarith only [sq_nonneg (2*D*t-d*θ*C),mul_le_mul_of_nonneg_left he.le (mul_pos hd ht).le,
    show 0 < d*θ^2*D*A by positivity]

lemma split_coeff {θ : ℝ} (hk : 0 < k κ d) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    0 ≤ k κ d-d*θ*κ.m/2 ∧ min (k κ d) 1 ≤ k κ d-d*θ*κ.m := by
  have hi := mul_le_mul_of_nonneg_left (min_le_left (k κ d) 1) (sub_nonneg.mpr ht')
  have hj := mul_le_mul_of_nonneg_left (min_le_right (k κ d) 1) ht
  have hn : 0 < min (k κ d) 1 := lt_min hk zero_lt_one
  unfold k at *
  constructor <;> linarith only [hi,hj,hn,hk]

lemma Walk.paired (hS : 0 < S) (hd : 0 < d) (hk : 0 < k κ d) (g : E) (w : ℝ) :
    ∃ B < (S^2+d*(-2*w*S+κ.A*S^2)+d^2*‖g‖^2),
    ∀ ε : ℝ, 0 < ε → ∀ Y : Walk g κ w S ε, ‖Y.Y S+d • g‖^2 ≤ B+ε*(d*S^2) := by
  have hA := κ.Apos
  obtain ⟨θ,ht,ht',hθ⟩ := narrow (C:=2*‖g‖+|κ.m| * S) hd (lt_min hk zero_lt_one)
    (show 0 < κ.A*S^2 by positivity)
  refine ⟨S^2+d*(-2*w*S+κ.A*S^2)+d^2*‖g‖^2-d*θ*(κ.A*S^2)/4,
    sub_lt_self _ (by positivity),?_⟩
  intro ε he Y
  have hs := right_mem_Icc.mpr hS.le
  have hq : S/2 ∈ Icc (0:ℝ) S := ⟨by linarith,by linarith⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (Y.bound hq) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (Y.dist hq hs hq.2) 2
  let V := Y.Y S-(2:ℝ) • Y.Y (S/2)
  have hp : ‖Y.Y S‖^2+‖V‖^2 ≤ S^2 := by
    rw [norm_sub_sq_real] at h2
    unfold V
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith only [h1,h2]
  have hm : 4*‖Y.Y (S/2)‖^2 = ‖Y.Y S‖^2-2*⟪Y.Y S,V⟫+‖V‖^2 := by
    rw [← norm_sub_sq_real,show Y.Y S-V= (2:ℝ) • Y.Y (S/2) by unfold V;abel,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    ring
  have hmv : 2*⟪g,V⟫-κ.m*⟪Y.Y S,V⟫ ≤ (2*‖g‖+|κ.m| * S)*‖V‖ := by
    have hi := neg_le_abs (κ.m*⟪Y.Y S,V⟫)
    rw [abs_mul] at hi
    have hj := (abs_real_inner_le_norm (Y.Y S) V).trans
      (mul_le_mul_of_nonneg_right (Y.bound hs) (norm_nonneg V))
    linarith only [hi,mul_le_mul_of_nonneg_left hj (abs_nonneg κ.m),real_inner_le_norm g V]
  have ho : 2*⟪g,Y.Y S⟫ ≤ -2*w*S+κ.a*S^2/2+ε*S^2+
      κ.m/2*(‖Y.Y S‖^2+‖V‖^2)+(2*‖g‖+|κ.m| * S)*‖V‖ := by
    have hv : ⟪g,V⟫=⟪g,Y.Y S⟫-2*⟪g,Y.Y (S/2)⟫ := by
      unfold V;rw [inner_sub_right,real_inner_smul_right]
    linarith only [hmv,congrArg (fun x => κ.m*x) hm,hv,Y.obs (S/2) hq,mul_pos he (sq_pos_of_pos hS)]
  obtain ⟨hh0,hh1⟩ := split_coeff hk ht.le ht'
  have hi := mul_le_mul_of_nonneg_left hp hh0
  have hj := mul_le_mul_of_nonneg_right hh1 (sq_nonneg ‖V‖)
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm g,
    norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  have ht0 := mul_le_mul_of_nonneg_left (Y.obs S hs) (mul_nonneg hd.le (sub_nonneg.mpr ht'))
  have ht1 := mul_le_mul_of_nonneg_left ho (mul_pos hd ht).le
  have ht2 := hθ ‖V‖
  unfold Param.A
  unfold Param.A at ht2
  unfold k at hi hj ht2
  linarith only [hi,hj,ht0,ht1,ht2]

variable [CompleteSpace E] {F : Smooth E} {x : E}

theorem elementary_strict (hd : 0 < d) (hk : 0 < k κ d) (hf : Strong F κ.lower)
    (pl : PL F (κ.a/(1+κ.a))) (hw : 0 < w)
    (hv : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2) :
    2*κ.a*F.f (x-(1+d) • F.g x) < d^2*(2*κ.a*F.f x) +
      (1-quadPoly κ d)*(1+d)*w^2/(κ.a+1+d*κ.A) := by
  have ha := κ.ha
  have hA := κ.Apos
  let S := (1+d)*w/(κ.a+1+d*κ.A)
  have hS : 0 < S := by unfold S; positivity
  have heq : (κ.a+1+d*κ.A)*S = (1+d)*w := mul_div_cancel₀ _ (by positivity)
  have hs : κ.a*S < w := by
    unfold S
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    unfold Param.A
    unfold k at hk
    linarith only [mul_pos hk hw]
  have heq' : (w-κ.a*S)^2+κ.a*(S^2+d*(-2*w*S+κ.A*S^2)+d^2*‖F.g x‖^2)
      = d^2*(2*κ.a*F.f x) + (1-quadPoly κ d)*(1+d)*w^2/(κ.a+1+d*κ.A) := by
    rw [hv,show (1-quadPoly κ d)*(1+d)*w^2/(κ.a+1+d*κ.A) =
      (1-quadPoly κ d)*w*S by unfold S; ring]
    unfold quadPoly B Param.n
    unfold Param.A at heq ⊢
    linear_combination (κ.a*S-(1-d)*w) * heq
  rw [← heq']
  obtain ⟨T,hT,hT'⟩ := Walk.paired hS hd hk (F.g x) w
  refine lt_of_le_of_lt (b:=(w-κ.a*S)^2+κ.a*T) ?_
    (by linarith only [mul_lt_mul_of_pos_left hT ha])
  apply drop_error (k:=κ.a*(d*S^2+errBudget S d ‖F.g x‖))
  intro ε he he'
  obtain ⟨Y,H⟩ := path_witness hf hd.le hS hs hv pl he he'
  have hmul := mul_le_mul_of_nonneg_left H ha.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ ha.ne'] at hmul
  linarith only [hmul,mul_le_mul_of_nonneg_left (hT' ε he Y) ha.le]

#print axioms elementary_strict
end PL01.Family
