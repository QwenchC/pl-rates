import Family.Restart
/-! A quadratic bound shared by arbitrary test points, with the lower-curvature correction. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {d r w S t j Q W R : ℝ}

variable {ε η : ℝ}
def capError (κ : Param) (F : Smooth E) (x : E) (y : E) (S : ℝ) :=
  3*‖F.g x‖^2+2*F.f y+(S+‖(x-F.g x)-y‖)^2+‖F.g y-F.g x‖^2+
  2*κ.n^2*(‖F.g y‖+ (S+‖(x-F.g x)-y‖))^2

lemma Cap.refine_at (Y : Cap F x κ w S ε η) (hl : Strong F κ.lower) (hS : 0 < S)
    (he : 0 < η) (he' : η < 1/2) :
    ∀ y : E, let Z := Y.Y S+((x-F.g x)-y)
    2*F.f y+κ.n*‖F.g y+Z‖^2 ≤ (w-κ.a*S)^2/κ.a+‖Z‖^2+η*capError κ F x y S := by
  intro y Z
  let v := κ.n • (F.g y+Z)
  have hv := Y.cone (y+v)
  have hx : y+v-(x-F.g x+Y.Y S+η • F.g x) = v-Z-η • F.g x := by unfold Z;abel
  rw [hx,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos he,inner_sub_left,norm_sub_sq_real] at hv
  have hq := hl y (y+v)
  rw [add_sub_cancel_left] at hq
  have ha := κ.ha
  have hn := κ.npos
  have hz : ‖Z‖ ≤ S+‖(x-F.g x)-y‖ := by
    refine (norm_add_le _ _).trans ?_
    exact add_le_add (Y.bound (right_mem_Icc.mpr hS.le)) le_rfl
  have hc := sq_nonneg ‖F.g y-F.g x-v‖
  rw [norm_sub_sq_real,inner_sub_left,real_inner_comm v (F.g x)] at hc
  have hj := sq_nonneg ‖Z-F.g x‖
  rw [norm_sub_sq_real] at hj
  have hi : 2*⟪F.g y,v⟫+2*⟪v,Z⟫+(κ.lower-1)*‖v‖^2 = κ.n*‖F.g y+Z‖^2 := by
    rw [real_inner_comm Z v,← mul_add,← inner_add_left]
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
      abs_of_pos hn]
    have h : κ.lower*κ.n= -κ.m := div_mul_cancel₀ _ hn.ne'
    have h' : κ.lower*κ.n-κ.n= -1 := by rw [h,Param.n];ring
    linear_combination (κ.n*‖F.g y+Z‖^2)*h'
  have hV : ‖v‖^2 ≤ κ.n^2*(‖F.g y‖+(S+‖(x-F.g x)-y‖))^2 := by
    rw [show v=κ.n • (F.g y+Z) by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hn,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_add_le _ _).trans (by gcongr)) _) (sq_nonneg _)
  change 2*F.f y+κ.n*‖F.g y+Z‖^2 ≤ (w-κ.a*S)^2/κ.a+‖Z‖^2+
     η*(3*‖F.g x‖^2+2*F.f y+(S+‖(x-F.g x)-y‖)^2+‖F.g y-F.g x‖^2+
       2*κ.n^2*(‖F.g y‖+ (S+‖(x-F.g x)-y‖))^2)
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (κ.lower_le.trans κ.pl_lt).le (sq_nonneg ‖v‖)) he.le
  linarith only [hv,hi,hb,mul_le_mul_of_nonneg_left hV he.le,mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ 1-η),
    mul_nonneg he.le hc,mul_nonneg he.le hj,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) he.le,
    show 0 ≤ η*((w-κ.a*S)^2/κ.a) by positivity,mul_nonneg he.le (sq_nonneg ‖F.g x‖)]

def slack (F : Smooth E) (κ : Param) (W : ℝ) (o x : E) :=
  W+‖x-o‖^2-2*F.f x-κ.n*‖F.g x-(x-o)‖^2
def excess (F : Smooth E) (x : E) (Q : ℝ) := Q*(2*F.f x-‖F.g x‖^2)

def Shares (F : Smooth E) (κ : Param) (x : E) (d Q j : ℝ) :=
  ∀ u v : E, ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ o : E,
    let W := excess F x Q
    (-ε*K ≤ slack F κ W o x ∧
    -ε*K ≤ slack F κ W o u ∧
    -ε*K ≤ slack F κ W o v ∧
    ‖step F (1+d) x-o‖^2+j*slack F κ W o x ≤ Q*‖F.g x‖^2+ε*K)

lemma Cap.contact (Y : Cap F x κ w S ε η) (hl : Strong F κ.lower) (hS : 0 < S)
    (he : 0 < η) (he' : η ≤ ε) (hε : ε < 1/2) (z : E) :
    -ε*|capError κ F x z S| ≤ slack F κ ((w-κ.a*S)^2/κ.a) (center F x (Y.Y S)) z := by
  have h := Y.refine_at hl hS he (he'.trans_lt hε) z
  have hu : z-center F x (Y.Y S) = -(Y.Y S+((x-F.g x)-z)) := by unfold center;abel
  rw [slack,hu,sub_neg_eq_add,norm_neg]
  have hh := (mul_le_mul_of_nonneg_left (le_abs_self (capError κ F x z S)) he.le).trans
    (mul_le_mul_of_nonneg_right he' (abs_nonneg _))
  linarith only [h,hh]

lemma start_slack (x Y : E)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2) (S : ℝ) :
    slack F κ ((w-κ.a*S)^2/κ.a) (center F x Y) x = gap κ (F.g x) w S Y := by
  rw [slack,show x-center F x Y=F.g x-Y by unfold center;abel,sub_sub_cancel,
    norm_sub_sq_real,gap,Param.n]
  have ha := κ.ha
  field_simp
  linarith only [hval]

lemma simultaneous {g : WithLp 2 (E × ℝ)} {c b₀ : ℝ}
    (C : Barrier g κ w S c b₀) (D : C.EndData d)
    (hg : g=embed (F.g x)) (hQ : ‖C.Z S+d • g‖^2 ≤ Q*‖g‖^2)
    (hr : (w-κ.a*S)^2=Q*w^2)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F κ.p) (hf : Strong F κ.lower) : Shares F κ x d Q D.j := by
  intro u v
  subst g
  have ha := κ.ha
  let K := D.l*(1/(min κ.A κ.a*w))*S
  let M := max K (max |capError κ F x x S| (max |capError κ F x u S| |capError κ F x v S|))
  refine ⟨M,?_⟩
  intro ε he he'
  obtain ⟨η,hη,hη',⟨Y⟩⟩ := full_path hf C.time C.stop hval pl he he'
  let o := center F x (Y.Y S)
  have hW : excess F x Q=(w-κ.a*S)^2/κ.a := by
    rw [excess,hr]
    field_simp
    linear_combination Q*hval
  refine ⟨o,?_⟩
  intro W
  unfold W
  rw [hW]
  have err (s : E) (h : |capError κ F x s S| ≤ M) :
      -ε*M ≤ slack F κ ((w-κ.a*S)^2/κ.a) o s :=
    (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr he.le)).trans (Y.contact hf C.time hη hη' he' s)
  refine ⟨err _ ((le_max_left _ _).trans (le_max_right _ _)),
    err _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    err _ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),?_⟩
  have hu := C.distance_penalty D (Y:=Y.toWalk.up) he
  change ‖embed (Y.Y S)+d • embed (F.g x)‖^2 + D.j*gap κ (embed (F.g x)) w S (embed (Y.Y S)) ≤
    _ + ε*K at hu
  rw [← map_smul,← map_add,embed_norm,embed_gap] at hu
  rw [embed_norm,← map_smul] at hQ
  rw [show step F (1+d) x-o= -(Y.Y S+d • F.g x) by unfold o step center;module,norm_neg,
    start_slack _ _ hval]
  exact hu.trans (add_le_add hQ (mul_le_mul_of_nonneg_left (le_max_left _ _) he.le))

lemma slack_nn (hl : Strong F κ.lower) (h : TopQuad F o W) (x : E) :
    0 ≤ slack F κ W o x := by
  let v := κ.n • (F.g x-(x-o))
  have hv := hl x (x+v)
  rw [add_sub_cancel_left] at hv
  have hh := h (x+v)
  rw [show x+v-o=x-o+v by abel,norm_add_sq_real] at hh
  have hn := κ.npos
  have he : 2*⟪F.g x,v⟫-2*⟪x-o,v⟫+(κ.lower-1)*‖v‖^2=κ.n*‖F.g x-(x-o)‖^2 := by
    rw [← mul_sub,← inner_sub_left]
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos hn]
    have h : κ.lower*κ.n= -κ.m := div_mul_cancel₀ _ hn.ne'
    have h' : κ.lower*κ.n-κ.n= -1 := by rw [h,Param.n];ring
    linear_combination (κ.n*‖F.g x-(x-o)‖^2)*h'
  unfold slack
  linarith only [hv,hh,he]
theorem Pattern.sharing (C : Pattern κ d r) (hz : 0 < C.z)
    (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u) (x : E) :
    Shares F κ x d (r^2) (C.z/C.v) := by
  have hv' := hz.trans C.later
  rcases le_or_gt (2*F.f x) (‖F.g x‖^2) with h|h
  · have hh := le_antisymm h (F.descent hn x)
    have hu := upper_quad F x
    rw [hh,sub_self] at hu
    intro u v
    refine ⟨0,?_⟩
    intro ε _ _
    refine ⟨x-F.g x,?_⟩
    dsimp only [excess]
    rw [hh,sub_self,mul_zero,mul_zero,mul_zero,add_zero]
    have h0 : slack F κ 0 (x-F.g x) x=0 := by simp only [slack,sub_sub_cancel,hh,sub_self,norm_zero];ring
    rw [h0,mul_zero,add_zero]
    refine ⟨le_refl _,slack_nn hf hu u,slack_nn hf hu v,?_⟩
    rw [show PL01.step F (1+d) x-(x-F.g x)= -(d • F.g x) by unfold PL01.step;module,
      norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right C.d_bound (sq_nonneg _)
  have ha := κ.ha
  let w := Real.sqrt (2*κ.a*F.f x-κ.a*‖F.g x‖^2)
  have hp : 0 < 2*κ.a*F.f x-κ.a*‖F.g x‖^2 := by linarith only [mul_lt_mul_of_pos_left h ha]
  have hw : 0 < w := Real.sqrt_pos.mpr hp
  have hv : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2 := by
    unfold w
    rw [Real.sq_sqrt hp.le]
    ring
  have hm : w ≤ ‖F.g x‖ := by
    apply (sq_le_sq₀ hw.le (norm_nonneg _)).mp
    have hh := pl x
    rw [Param.p] at hh
    field_simp at hh
    linarith only [hv,hh]
  have hg := hw.trans_le hm
  let D := up_axes (F.g x) hg
  let c := ‖F.g x‖/(M C.z*w)
  have hc : 0 < c := div_pos hg (mul_pos (Mpos _) hw)
  have he : c • C.g D w = embed (F.g x) := by
    change c • (M C.z*w) • ‖F.g x‖⁻¹ • toLp 2 (F.g x,(0:ℝ)) = toLp 2 (F.g x,(0:ℝ))
    rw [smul_smul,show c*(M C.z*w) = ‖F.g x‖ from
      div_mul_cancel₀ _ (mul_pos (Mpos _) hw).ne',smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
  have he' := (mul_eq_zero.mp C.flat).resolve_left hz.ne'
  have hρ : C.ρ=r := by rw [C.end₂,he',mul_zero,add_zero]
  have hP : C.P=r := by linarith only [C.end₁,he']
  have hQ : ‖(C.barrier D hw hc).Z (C.time w)+d • c • C.g D w‖^2 ≤
      r^2*‖c • C.g D w‖^2 := by
    rw [C.terminal_norm D hw hc,norm_smul,Real.norm_eq_abs,abs_of_pos hc,C.gnorm D hw,hP]
    simp only [mul_pow,Msq]
    exact le_of_eq (by ring)
  have hr : (w-κ.a*C.time w)^2=r^2*w^2 := by rw [C.final_w,hρ,mul_pow]

  have hJ : (C.terminal D hw hc).j=C.z/C.v := by
    change C.z*r*w/C.B w (C.time w) = _
    rw [C.B_end hw,hρ]
    have := C.rpos
    field_simp
  rw [← hJ]
  exact simultaneous (C.barrier D hw hc) (C.terminal D hw hc) he hQ hr hv pl hf

theorem Param.shares (κ : Param) (pl : PL F κ.p) (hf : Strong F κ.lower) (hn : ∀ u, 0 ≤ F.f u)
    (x : E) : Shares F κ x κ.d κ.Q κ.j := (zig κ).sharing (star_spec κ).1 pl hf hn x

#print axioms Pattern.sharing
end PL01.Family
