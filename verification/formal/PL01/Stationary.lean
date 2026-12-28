import PL01.Contact
/-! First-order necessary conditions at a putative smooth maximizer. -/
open Set Filter Real InnerProductSpace
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x u : E} {H : E →L[ℝ] E} {p h r d : ℝ}

lemma Smooth.symm (hH : HasFDerivAt F.g H x) (u v : E) :
    ⟪H u,v⟫ = ⟪H v,u⟫ := by
  let J : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hj : HasFDerivAt (fun z => (toDual ℝ E) (F.g z)) (J.comp H) x :=
    J.hasFDerivAt.comp x hH
  exact second_derivative_symmetric (fun z => (F.grad z).hasFDerivAt) hj u v

omit [CompleteSpace E] in
lemma deriv_line (x u : E) : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x

lemma deriv_grad_line (hH : HasFDerivAt F.g H x) (u : E) :
    HasDerivAt (fun t : ℝ => F.g (x+t • u)) (H u) 0 :=
  (show HasFDerivAt F.g H (x+(0:ℝ) • u) by simpa using hH).comp_hasDerivAt _ (deriv_line x u)

lemma deriv_fun_line (F : Smooth E) (x u : E) :
    HasDerivAt (fun t : ℝ => F.f (x+t • u)) ⟪F.g x,u⟫ 0 := by
  simpa using apply_chain_at (F.grad _) (deriv_line x u)

/-- The true objective-gap bound is valid at every point of this function. -/
def Attains (F : Smooth E) (x : E) (h r : ℝ) :=
  (∀ z, F.f (step F h z) ≤ r^2*F.f z) ∧ F.f (step F h x) = r^2*F.f x

lemma Attains.stationary (B : Attains F x h r) (hH : HasFDerivAt F.g H x) (u : E) :
    ⟪F.g (step F h x),u-h • H u⟫ = r^2*⟪F.g x,u⟫ := by
  let y (t : ℝ) := x+t • u
  have hy : y 0=x := by simp [y]
  have hs : HasDerivAt (fun t => step F h (y t)) (u-h • H u) 0 :=
    (deriv_line x u).sub ((deriv_grad_line hH u).const_smul h)
  have hd := (apply_chain_at (F.grad _) hs).sub ((deriv_fun_line F x u).const_mul (r^2))
  have hm : IsLocalMax (fun t => F.f (step F h (y t))-r^2*F.f (y t)) 0 := by
    apply IsMaxOn.isLocalMax (s:=univ) _ (by simp)
    intro t _
    dsimp only
    rw [hy,B.2,sub_self]
    exact sub_nonpos.mpr (B.1 _)
  have he := hm.hasDerivAt_eq_zero hd
  rw [hy,sub_eq_zero] at he
  exact he

lemma pl_stationary (pl : PL F p) (he : 2*p*F.f x = ‖F.g x‖^2)
    (hH : HasFDerivAt F.g H x) (u : E) : ⟪u,H (F.g x)⟫ = p*⟪u,F.g x⟫ := by
  have hd := (deriv_grad_line hH u).norm_sq.sub ((deriv_fun_line F x u).const_mul (2*p))
  have hm : IsLocalMin (fun t : ℝ => ‖F.g (x+t • u)‖^2-2*p*F.f (x+t • u)) 0 := by
    apply IsMinOn.isLocalMin (s:=univ) _ (by simp)
    intro t _
    dsimp only
    rw [zero_smul,add_zero,he,sub_self]
    exact sub_nonneg.mpr (pl _)
  have heq := hm.hasDerivAt_eq_zero hd
  rw [zero_smul,add_zero,real_inner_comm (H u),Smooth.symm hH,real_inner_comm u] at heq
  rw [real_inner_comm u (F.g x)] at heq
  linarith only [heq]

lemma Smooth.contact_grad (hv : F.f (x+u) ≤ F.f x+⟪F.g x,u⟫-‖u‖^2/2) :
    F.g (x+u) = F.g x-u := by
  let v := F.g (x+u)-F.g x+u
  let t := -(1/2:ℝ) • v
  have hlo := (abs_le.mp (F.quadratic x (u+t))).1
  have hhi := (abs_le.mp (F.quadratic (x+u) t)).2
  rw [add_assoc] at hhi
  rw [inner_add_right,norm_add_sq_real] at hlo
  have h1 : 0 ≤ ⟪v,t⟫+‖t‖^2 := by
    unfold v
    rw [inner_add_left,inner_sub_left]
    linarith only [hlo,hhi,hv]
  unfold t at h1
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_neg (by norm_num)] at h1
  have h2 : v = 0 := norm_eq_zero.mp (by nlinarith only [h1,norm_nonneg v])
  have h3 : F.g (x+u) - (F.g x-u) = v := by unfold v;abel
  exact sub_eq_zero.mp (h3.trans h2)

lemma Smooth.contact_line (he : F.g (x+u) = F.g x-u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    F.g (x+t • u) = F.g x-t • u := by
  let v := F.g (x+t • u)-F.g x
  have ha : ‖v‖ ≤ t*‖u‖ := by
    refine (F.lip _ _).trans ?_
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  have hb : ‖v+u‖ ≤ (1-t)*‖u‖ := by
    have h := F.lip (x+t • u) (x+u)
    rw [he,show x+t • u-(x+u) = -((1-t) • u) by module,norm_neg,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
    rwa [show v+u=F.g (x+t • u)-(F.g x-u) by unfold v;abel]
  have hv : v+t • u=0 := by
    apply norm_eq_zero.mp
    apply (sq_eq_sq₀ (norm_nonneg _) (le_refl (0:ℝ))).mp
    apply le_antisymm _ (by simp)
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2)
      (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) ht.1
    rw [norm_add_sq_real] at h2
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    linarith only [h1,h2]
  rw [← sub_eq_zero,show F.g (x+t • u)-(F.g x-t • u)=v+t • u by unfold v;abel,hv]

lemma Smooth.contact_hessian (hH : HasFDerivAt F.g H x)
    (he : F.g (x+u) = F.g x-u) : H u = -u := by
  have h1 := (deriv_grad_line hH u).hasDerivWithinAt (s:=Icc (0:ℝ) 1)
  have h2 : HasDerivAt (fun t : ℝ => F.g x-t • u) (-u) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_sub (F.g x)
  have h3 := h2.hasDerivWithinAt.congr (s:=Icc (0:ℝ) 1)
    (f₁:=fun t => F.g (x+t • u)) (fun _ ht => Smooth.contact_line he ht) (by simp)
  have hu := uniqueDiffOn_Icc (zero_lt_one' ℝ) 0 (left_mem_Icc.mpr zero_le_one)
  exact (h1.derivWithin hu).symm.trans (h3.derivWithin hu)

lemma Attains.exclude_active (B : Attains F x h r) (hH : HasFDerivAt F.g H x)
    (hp : PL F p) (he : 2*p*F.f x = ‖F.g x‖^2) (hg : 0 < ‖F.g x‖)
    (hn : ‖F.g (step F h x)‖ = r*‖F.g x‖) (hr : 0 < r) (gap : |1-p*h| < r) :
    False := by
  let v := F.g (step F h x)
  have Hs := B.stationary hH (F.g x)
  rw [inner_sub_right,real_inner_smul_right,pl_stationary hp he hH,
    real_inner_self_eq_norm_sq] at Hs
  have hi : (1-p*h)*⟪v,F.g x⟫ = r^2*‖F.g x‖^2 := by unfold v;linarith only [Hs]
  have had := abs_real_inner_le_norm v (F.g x)
  have nn : ‖v‖=r*‖F.g x‖ := hn
  rw [nn] at had
  have hl := (mul_le_mul_of_nonneg_left had (abs_nonneg (1-p*h))).trans_lt
    (mul_lt_mul_of_pos_right gap (by positivity))
  rw [← abs_mul,hi,abs_of_nonneg (by positivity)] at hl
  linarith only [hl]

lemma Attains.exclude_contact (B : Attains F x (1+d) r) (hH : HasFDerivAt F.g H x)
    (hd : 0 ≤ d) (hr : d < r) (hr' : r < 1)
    (hg : 0 < ‖F.g x‖) (hn : ‖F.g (step F (1+d) x)‖ = r*‖F.g x‖)
    (he : H (endpoint F x d) = -endpoint F x d) : False := by
  let v := F.g (step F (1+d) x)
  have hs := B.stationary hH (endpoint F x d)
  rw [he,smul_neg,sub_neg_eq_add,inner_add_right,real_inner_smul_right,endpoint,
      inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_comm (F.g x) (F.g (step F (1+d) x)),hn] at hs
  have heq : (r^2-(2+d)*d)*⟪F.g x,v⟫ = 2*r^2*‖F.g x‖^2 := by
    unfold v
    linarith only [hs]
  have hr₀ := hd.trans_lt hr
  have gap : |r^2-(2+d)*d| < 2*r := by
    rw [abs_lt]
    constructor
    · linarith only [mul_pos (sub_pos.mpr hr) (show 0 < 2+d+r by positivity)]
    · linarith only [mul_pos hr₀ (sub_pos.mpr hr'),hr₀,hd,sq_nonneg d]
  have had := abs_real_inner_le_norm (F.g x) v
  have nn : ‖v‖ = r*‖F.g x‖ := hn
  rw [nn] at had
  have hl := (mul_le_mul_of_nonneg_left had (abs_nonneg (r^2-(2+d)*d))).trans_lt
    (mul_lt_mul_of_pos_right gap (by positivity))
  rw [← abs_mul,heq,abs_of_nonneg (by positivity)] at hl
  linarith only [hl]

lemma Tight.hessian {a w S : ℝ} (B : Tight F x a w S d r)
    (ha : 0 < a) (hval : 2*a*F.f x=w^2+a*‖F.g x‖^2)
    (hH : HasFDerivAt F.g H x)
    (ho : -2*w*S+a*S^2 ≤ 2*⟪F.g x,endpoint F x d⟫-1/2*‖endpoint F x d‖^2) :
    H (endpoint F x d) = -endpoint F x d := by
  let u := endpoint F x d
  have hc := B.support (x+(1/2:ℝ) • u)
  have he : x+(1/2:ℝ) • u-(x-F.g x+endpoint F x d) = F.g x-(1/2:ℝ) • u := by
    unfold u;module
  rw [he,norm_sub_sq_real] at hc
  have hv : F.f (x+(1/2:ℝ) • u) ≤ F.f x+⟪F.g x,(1/2:ℝ) • u⟫-
      ‖(1/2:ℝ) • u‖^2/2 := by
    have ht : (w-a*S)^2/a = 2*F.f x-‖F.g x‖^2-2*w*S+a*S^2 := by
      rw [div_eq_iff ha.ne']
      linarith only [hval]
    rw [ht,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)] at hc
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    change -2*w*S+a*S^2 ≤ 2*⟪F.g x,u⟫-1/2*‖u‖^2 at ho
    linarith only [hc,ho]
  have ht := Smooth.contact_hessian hH (Smooth.contact_grad hv)
  rw [map_smul,← smul_neg] at ht
  exact (smul_right_injective E (by norm_num : (1/2:ℝ) ≠ 0)) ht

#print axioms Attains.exclude_contact
end PL01
