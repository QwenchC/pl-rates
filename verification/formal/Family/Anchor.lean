import Family.Pencil
/-! Linear combinations of the shared quadratic bounds at two successive gradients. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {s d d' Q Q' j j' Γ P t T : ℝ}


def cpoly (κ : Param) (s : ℝ) := 1+2*s+κ.m*s^2
def firstSquare (κ : Param) (s d Q Γ P T : ℝ) :=
  (Γ-P+T)*Q-Γ*(s-d)^2-T*cpoly κ s
def firstCross (κ : Param) (s d Γ T : ℝ) := Γ*(s-d)+T*k κ s
def auxSquare (κ : Param) (Γ P T : ℝ) := Γ-κ.m*(P-T)
def upperFirst (κ : Param) (s d Q Γ P T : ℝ) (x : ℝ) (g h b : E) :=
  (P*Q+T*(1-Q))*x+firstSquare κ s d Q Γ P T*‖g‖^2-
  P*κ.n*‖h‖^2-auxSquare κ Γ P T*‖b‖^2+2*(P*κ.n)*⟪h,b⟫-
  2*firstCross κ s d Γ T*⟪g,b⟫

lemma slack_start (F : Smooth E) (κ : Param) (x o : E) (s Q : ℝ) :
    let b := step F (1+s) x-o
    slack F κ (excess F x Q) o x =
      (Q-1)*(2*F.f x)+(cpoly κ s-Q)*‖F.g x‖^2+
      2*k κ s*⟪F.g x,b⟫+κ.m*‖b‖^2 := by
  intro b
  rw [slack,excess,show x-o=(1+s) • F.g x+b by unfold b step;module,
    show F.g x-((1+s) • F.g x+b)= -(s • F.g x+b) by module,norm_neg,
    norm_add_sq_real,norm_add_sq_real,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
    real_inner_smul_left,real_inner_smul_left,Param.n,k,cpoly]
  ring

lemma slack_at (F : Smooth E) (κ : Param) (y o : E) (W : ℝ) :
    slack F κ W o y =
      W-2*F.f y+κ.m*‖y-o‖^2-κ.n*‖F.g y‖^2+2*κ.n*⟪F.g y,y-o⟫ := by
  rw [slack,norm_sub_sq_real (F.g y),real_inner_comm (y-o) (F.g y),Param.n]
  ring

lemma first_identity (F : Smooth E) (κ : Param) (x o : E) (s d Q Γ P T : ℝ) :
    let y := step F (1+s) x
    let W := excess F x Q
    upperFirst κ s d Q Γ P T (2*F.f x) (F.g x) (F.g y) (y-o)-P*(2*F.f y) =
      Γ*(Q*‖F.g x‖^2-‖step F (1+d) x-o‖^2)
      -T*slack F κ W o x+P*slack F κ W o y := by
  intro y W
  have hb : step F (1+d) x-o=(s-d) • F.g x+(y-o) := by unfold y step;module
  have h : slack F κ W o x =
      (Q-1)*(2*F.f x)+(cpoly κ s-Q)*‖F.g x‖^2+
      2*k κ s*⟪F.g x,y-o⟫+κ.m*‖y-o‖^2 := slack_start F κ x o s Q
  rw [hb,h,slack_at F κ y,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,upperFirst,firstSquare,firstCross,auxSquare]
  unfold W excess
  ring

lemma Shares.first (h : Shares F κ x d Q j) (s : ℝ) (hΓ : 0 ≤ Γ) (hP : 0 ≤ P)
    (hT : T ∈ Icc (0:ℝ) (Γ*j)) :
    let y := step F (1+s) x
    ∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ε < 1/2 → ∃ b : E, P*(2*F.f y) ≤
      upperFirst κ s d Q Γ P T (2*F.f x) (F.g x) (F.g y) b+ε*M := by
  intro y
  obtain ⟨K,hK⟩ := h y y
  refine ⟨(Γ+(Γ*j-T)+P)*K,?_⟩
  intro ε he he'
  obtain ⟨o,hx,hy,_,hh⟩ := hK ε he he'
  refine ⟨y-o,?_⟩
  rw [← sub_le_iff_le_add',← neg_sub,first_identity F κ x o s d]
  linarith only [mul_le_mul_of_nonneg_left hh hΓ,mul_le_mul_of_nonneg_left hx
    (sub_nonneg.mpr hT.2),mul_le_mul_of_nonneg_left hy hP]

def farther (κ : Param) (s d t : ℝ) (F : Smooth E) (x : E) :=
  let y := step F (1+s) x
  step F (1+d) y-t • link κ s (F.g x) (F.g y)
def lastSquare (κ : Param) (s t : ℝ) := t*cpoly κ s+t^2*(k κ s)^2
def lastCross (κ : Param) (s d t : ℝ) := t*k κ s*(1+d-κ.n*t)
def lastCost (κ : Param) (d t : ℝ) := t*κ.n*(1+2*d-κ.n*t)
def upperLast (κ : Param) (s d Q t : ℝ) (x y : ℝ) (g h : E) :=
  (Q+t)*y-t*x+lastSquare κ s t*‖g‖^2+
    2*lastCross κ s d t*⟪g,h⟫-lastCost κ d t*‖h‖^2

lemma slack_difference (F : Smooth E) (κ : Param) (x o : E) (s d W : ℝ) :
    let y := step F (1+s) x
    let v := link κ s (F.g x) (F.g y)
    let b := step F (1+d) y-o
    slack F κ W o x-slack F κ W o y =
      2*F.f y-2*F.f x+cpoly κ s*‖F.g x‖^2+
      2*k κ s*⟪F.g x,F.g y⟫-κ.n*‖F.g y‖^2+2*⟪v,d • F.g y+b⟫ := by
  intro y v b
  have he : d • F.g y+b=y-o-F.g y := by unfold b step;module
  have hh : x-o=(1+s) • F.g x+(y-o) := by unfold y step;module
  rw [he,slack_at,slack_at F κ y,hh,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,real_inner_smul_left,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  unfold v link k cpoly
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right (𝕜:=ℝ) (F.g x) (y-o),
    inner_sub_right (𝕜:=ℝ) (F.g y) (y-o),real_inner_self_eq_norm_sq,Param.n]
  ring

lemma last_identity (F : Smooth E) (κ : Param) (x o : E) (s d Q t : ℝ) :
    let y := step F (1+s) x
    let z := farther κ s d t F x
    let W := excess F y Q
    upperLast κ s d Q t (2*F.f x) (2*F.f y) (F.g x) (F.g y) - 2*F.f z =
      (Q*‖F.g y‖^2-‖step F (1+d) y-o‖^2)
      +t*(slack F κ W o x-slack F κ W o y)+slack F κ W o z+
        κ.n*‖F.g z-(z-o)‖^2 := by
  intro y z W
  let v := link κ s (F.g x) (F.g y)
  let b := step F (1+d) y-o
  have hh : slack F κ W o x-slack F κ W o y =
      2*F.f y-2*F.f x+cpoly κ s*‖F.g x‖^2+
      2*k κ s*⟪F.g x,F.g y⟫-κ.n*‖F.g y‖^2+2*⟪v,d • F.g y+b⟫ :=
    slack_difference F κ x o s d W
  have he : z-o=b-t • v := by change step F (1+d) y-t • v-o=_;unfold b;abel
  have hs : slack F κ W o z+κ.n*‖F.g z-(z-o)‖^2 =
      W+‖b-t • v‖^2-2*F.f z := by rw [slack,sub_add_cancel,he]
  rw [hh,add_assoc _ (slack F κ W o z),hs,norm_sub_sq_real b,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,real_inner_comm v b,inner_add_right (𝕜:=ℝ) v,real_inner_smul_right]
  have hv : ‖v‖^2=(k κ s)^2*‖F.g x‖^2-2*k κ s*κ.n*⟪F.g x,F.g y⟫+κ.n^2*‖F.g y‖^2 := by
    unfold v
    rw [link,norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (F.g y) (F.g x)]
    ring
  have hi : ⟪v,F.g y⟫=k κ s*⟪F.g x,F.g y⟫-κ.n*‖F.g y‖^2 := by
    unfold v link
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [hv,hi,upperLast,lastSquare,lastCross,lastCost]
  unfold W excess b
  ring

lemma Shares.last (h : Shares F κ (step F (1+s) x) d Q j) (ht : t ∈ Icc (0:ℝ) j) :
    let y := step F (1+s) x
    2*F.f (farther κ s d t F x) ≤ upperLast κ s d Q t (2*F.f x) (2*F.f y) (F.g x) (F.g y) := by
  intro y
  let z := farther κ s d t F x
  obtain ⟨K,hK⟩ := h x z
  apply drop_error (k:=(2+j)*K)
  intro ε he he'
  obtain ⟨o,hy,hx,hz,hh⟩ := hK ε he he'
  let W := excess F y Q
  have H : upperLast κ s d Q t (2*F.f x) (2*F.f y) (F.g x) (F.g y) - 2*F.f z =
      (Q*‖F.g y‖^2-‖step F (1+d) y-o‖^2)
      +t*(slack F κ W o x-slack F κ W o y)+slack F κ W o z+
        κ.n*‖F.g z-(z-o)‖^2 := last_identity F κ x o s d Q t
  change _ ≤ slack F κ W o y at hy
  change _ ≤ slack F κ W o x at hx
  change _ ≤ slack F κ W o z at hz
  change ‖step F (1+d) y-o‖^2+j*slack F κ W o y ≤ Q*‖F.g y‖^2+ε*K at hh
  change 2*F.f z ≤ _
  linarith only [H,hh,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hx ht.1,hz,mul_nonneg κ.npos.le (sq_nonneg ‖F.g z-(z-o)‖)]

#print axioms Shares.last
end PL01.Family
