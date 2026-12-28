import PL01.Line
/-! Equality analysis. Keep the quadratic upper bound for all test points,
before the single-point specialization in Anti.lean. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

structure Track (F : Smooth E) (x : E) (a w S ε : ℝ) extends Walk (F.g x) a w S ε where
  cone : ∀ u, (2*F.f u - (w-a*S)^2/a - ε*‖F.g x‖^2)*(1-ε) ≤
    ‖u-(x-F.g x+Y S+ε • F.g x)‖^2

theorem path_cone {F : Smooth E} {a w S ε : ℝ} {x : E}
    (ha : 0 < a) (hS : 0 < S) (hs : a*S < w)
    (hval : 2*a*F.f x = w^2+a*‖F.g x‖^2)
    (pl : PL F (a/(1+a))) (he : 0 < ε) (he' : ε < 1/2) :
    Nonempty (Track F x a w S ε) := by
  have hm : w^2 ≤ ‖F.g x‖^2 := by
    have h := pl x
    field_simp at h
    linarith
  let r := 1-ε
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  obtain ⟨J⟩ := Inverse.exists_inv F hr hr'
  let u := x-r • F.g x
  have hu : J.f u = F.f x-r/2*‖F.g x‖^2 := J.val_at x
  have hv : J.g u = F.g x := by unfold Inverse.g u; rw [J.right]
  have level (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) (v : E)
      (hc : J.f u-w*t+a/2*t^2 < J.f v) : w-a*t < ‖J.g v‖ := by
    have pp : 2*(a/(1+a))*F.f (J.P v) ≤ ‖J.g v‖^2 := pl _
    have eqn : 2*a*J.f v ≤ (1+a*ε)*‖J.g v‖^2 := by
      field_simp at pp
      unfold Inverse.f
      unfold r at *
      linarith only [pp]
    have ew : 2*a*J.f u = w^2 + a*ε*‖F.g x‖^2 := by
      rw [hu]
      unfold r
      linarith only [hval]
    have hw : 0 < w-a*t := by nlinarith [ht.2]
    by_contra! hn
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 := (pow_le_pow_left₀ hw.le (show w-a*t ≤ w by nlinarith [ht.1]) 2).trans hm
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_pos ha he).le
    linarith only [eqn,ew,h1,h3,mul_lt_mul_of_pos_left hc ha]
  obtain ⟨Y,V,h0,hD,hcost⟩ := clipped_descent u J.grad (by positivity) J.lip ha hS hs level
  have hder := fun t ht => (hD t ht).1
  have hspeed := fun t ht => (hD t ht).2
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : ‖Y t‖ ≤ t := by
    have h := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
       hder hspeed (left_mem_Icc.mpr hS.le) ht
    simpa [h0,Real.norm_eq_abs,abs_of_nonneg ht.1] using h
  have ho (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
      2*⟪F.g x,Y t⟫ - (1/2:ℝ)*‖Y t‖^2 ≤ -2*w*t+a*t^2+ε*t^2 := by
    have h := (J.lower u (Y t)).trans (hcost t ht)
    rw [hv] at h
    have hc : 1/(2*(1+r)) ≤ 1/4+ε/2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold r
      nlinarith
    linarith only [h,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Y t‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2) he.le]
  refine ⟨⟨⟨Y,V,h0,hder,hspeed,ho⟩,?_⟩⟩
  intro y
  have hx := J.upper (u+Y S) y
  have hc := hcost S (right_mem_Icc.mpr hS.le)
  rw [hu] at hc
  have hshift : 2*J.f (u+Y S) ≤ (w-a*S)^2/a + ε*‖F.g x‖^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ha]
    unfold r at hc
    linarith only [hval,mul_le_mul_of_nonneg_right hc ha.le]
  have eq : x-F.g x+Y S+ε • F.g x=u+Y S := by unfold u r;module
  change (2*F.f y - (w-a*S)^2/a - ε*‖F.g x‖^2)*r ≤ ‖y-(x-F.g x+Y S+ε • F.g x)‖^2
  rw [eq]
  field_simp at hx
  linarith only [hx,mul_le_mul_of_nonneg_right hshift hr.le]

variable {F : Smooth E} {x : E} {a w S d ε τ c b₀ r U : ℝ}

def errorAt (F : Smooth E) (x : E) (d S : ℝ) :=
  3*‖F.g x‖^2+2*F.f (step F (1+d) x)+(S+d*‖F.g x‖)^2+‖F.g (step F (1+d) x)-F.g x‖^2

lemma Track.improve (Y : Track F x a w S ε) (ha : 0 < a) (hd : 0 ≤ d) (hS : 0 < S)
    (he : 0 < ε) (he' : ε < 1/2) :
    let y := step F (1+d) x
    let Z := Y.Y S+d • F.g x
    2*F.f y+‖F.g y+Z‖^2/2 ≤ (w-a*S)^2/a+‖Z‖^2+ε*errorAt F x d S := by
  intro y Z
  let v := (1/2:ℝ) • (F.g y+Z)
  have hv := Y.cone (y+v)
  have hx : y+v-(x-F.g x+Y.Y S+ε • F.g x) = v-Z-ε • F.g x := by unfold y step Z;module
  rw [hx,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos he,inner_sub_left,norm_sub_sq_real] at hv
  have hq := (abs_le.mp (F.quadratic y v)).1
  have hz : ‖Z‖ ≤ S+d*‖F.g x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    exact add_le_add (Y.bound (right_mem_Icc.mpr hS.le)) le_rfl
  have hc := sq_nonneg ‖F.g y-F.g x-v‖
  rw [norm_sub_sq_real,inner_sub_left,real_inner_comm v (F.g x)] at hc
  have hj := sq_nonneg ‖Z-F.g x‖
  rw [norm_sub_sq_real] at hj
  have hi : 2*⟪F.g y,v⟫+2*⟪v,Z⟫-2*‖v‖^2 = ‖F.g y+Z‖^2/2 := by
    rw [real_inner_comm Z v,← mul_add,← inner_add_left]
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
    ring
  change 2*F.f y+‖F.g y+Z‖^2/2 ≤ (w-a*S)^2/a+‖Z‖^2+
     ε*(3*‖F.g x‖^2+2*F.f y+(S+d*‖F.g x‖)^2+‖F.g y-F.g x‖^2)
  linarith only [hv,hi,mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ 1-ε),
    mul_nonneg he.le hc,mul_nonneg he.le hj,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) he.le,
    show 0 ≤ ε*((w-a*S)^2/a) by positivity,mul_nonneg he.le (sq_nonneg ‖F.g x‖)]

def eps (n : ℕ) : ℝ := (1/(n+1))/3
lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps;positivity
lemma eps_lt (n : ℕ) : eps n < 1/2 := by
  unfold eps
  field_simp
  linarith [show (0:ℝ) ≤ n by positivity]
lemma eps_lim : Tendsto eps atTop (𝓝 0) := by
  unfold eps
  simpa using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const (3:ℝ)

/-- In an exact step, the endpoint of the auxiliary path is uniquely prescribed. -/
def endpoint (F : Smooth E) (x : E) (d : ℝ) :=
  -(d • F.g x) - F.g (step F (1+d) x)

structure Tight (F : Smooth E) (x : E) (a w S d r : ℝ) where
  paths : ∀ n, Track F x a w S (eps n)
  norm : ‖F.g (step F (1+d) x)‖ = r*‖F.g x‖
  lim : Tendsto (fun n => (paths n).Y S) atTop (𝓝 (endpoint F x d))
  support : ∀ u, 2*F.f u ≤ (w-a*S)^2/a+‖u-(x-F.g x+endpoint F x d)‖^2

lemma tight_of_bound
    (ha : 0 < a) (hd : 0 ≤ d) (hS : 0 < S) (hs : a*S < w)
    (hr : w-a*S=r*w) (hr' : 0 < r)
    (hval : 2*a*F.f x = w^2+a*‖F.g x‖^2)
    (pl : PL F (a/(1+a))) (heq : F.f (step F (1+d) x) = r^2*F.f x)
    {W K : ℝ} (hW : 0 ≤ W) (hW' : W ≤ r*‖F.g x‖)
    (upper : ∀ n, ∀ Y : Track F x a w S (eps n),
      ‖Y.Y S+d • F.g x‖^2 ≤ W^2 + eps n*K) :
    W = r*‖F.g x‖ ∧ Nonempty (Tight F x a w S d r) := by
  let y := step F (1+d) x
  let Y := fun n => (path_cone ha hS hs hval pl (eps_pos n) (eps_lt n)).some
  let Z := fun n => (Y n).Y S+d • F.g x
  let H := K+errorAt F x d S
  have hk : (w-a*S)^2/a + (r*‖F.g x‖)^2 = 2*F.f y := by
    unfold y
    rw [hr,heq]
    field_simp
    linear_combination -hval
  have imp (n : ℕ) : (r*‖F.g x‖)^2+‖F.g y+Z n‖^2/2 ≤ ‖Z n‖^2+eps n*errorAt F x d S := by
    have h : 2*F.f y+‖F.g y+Z n‖^2/2 ≤ (w-a*S)^2/a+‖Z n‖^2+eps n*errorAt F x d S :=
      (Y n).improve ha hd hS (eps_pos n) (eps_lt n)
    linarith only [hk,h]
  have hi (n : ℕ) : ‖Z n‖^2 ≤ W^2 + eps n*K := upper n (Y n)
  have hl : Tendsto (fun n => W^2+eps n*H) atTop (𝓝 (W^2)) := by
    simpa using (eps_lim.mul_const H).const_add (W^2)
  have hw : W = r*‖F.g x‖ := by
    apply le_antisymm hW'
    apply (sq_le_sq₀ (by positivity) hW).mp
    apply ge_of_tendsto hl
    filter_upwards with n
    unfold H
    linarith only [imp n,hi n,sq_nonneg ‖F.g y+Z n‖]
  have hlim : Tendsto (fun n => (Y n).Y S) atTop (𝓝 (endpoint F x d)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hm : Tendsto (fun n => √(2*eps n*H)) atTop (𝓝 0) := by
      simpa using ((eps_lim.const_mul 2).mul_const H).sqrt
    apply squeeze_zero (fun n => norm_nonneg _) _ hm
    intro n
    rw [show (Y n).Y S-endpoint F x d = F.g y+Z n by unfold endpoint Z y;abel]
    apply Real.le_sqrt_of_sq_le
    have hn := hi n
    rw [hw] at hn
    unfold H
    linarith only [imp n,hn]
  have hZ : Tendsto (fun n => ‖Z n‖^2) atTop (𝓝 (‖F.g y‖^2)) := by
    have ht : endpoint F x d+d • F.g x = -F.g y := by unfold endpoint y;abel
    simpa only [Z,ht,norm_neg] using (hlim.add_const (d • F.g x)).norm.pow 2
  have hn : ‖F.g y‖ = r*‖F.g x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    apply le_antisymm
    · rw [← hw]
      have ht : Tendsto (fun n => W^2+eps n*K) atTop (𝓝 (W^2)) := by
        simpa using (eps_lim.mul_const K).const_add (W^2)
      exact le_of_tendsto_of_tendsto' hZ ht hi
    · have ht : Tendsto (fun n => ‖Z n‖^2+eps n*errorAt F x d S) atTop (𝓝 (‖F.g y‖^2)) := by
        simpa using hZ.add (eps_lim.mul_const (errorAt F x d S))
      exact ge_of_tendsto ht (Eventually.of_forall (fun n =>
        by linarith only [imp n,sq_nonneg ‖F.g y+Z n‖]))
  refine ⟨hw,⟨⟨Y,hn,hlim,?_⟩⟩⟩
  intro u
  have h1 : Tendsto (fun n =>
      (2*F.f u - (w-a*S)^2/a - eps n*‖F.g x‖^2)*(1-eps n))
      atTop (𝓝 (2*F.f u - (w-a*S)^2/a)) := by
    simpa using (((eps_lim.mul_const (‖F.g x‖^2)).const_sub
      (2*F.f u - (w-a*S)^2/a)).mul (eps_lim.const_sub 1))
  have h2 : Tendsto (fun n => ‖u-(x-F.g x+(Y n).Y S+eps n • F.g x)‖^2)
      atTop (𝓝 (‖u-(x-F.g x+endpoint F x d)‖^2)) := by
    simpa using (((hlim.const_add (x-F.g x)).add
      (eps_lim.smul_const (F.g x))).const_sub u).norm.pow 2
  linarith only [le_of_tendsto_of_tendsto' h1 h2 (fun n => (Y n).cone u)]

#print axioms tight_of_bound
end PL01
