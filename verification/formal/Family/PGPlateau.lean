import Family.Normal
/-! A convex PL objective with a ray of minimizers. It beats the high-curvature scalar example. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

structure Plateau where
  p : ℝ
  β : ℝ
  d : ℝ
  hp : 1 < p
  hb : 0 < β
  ha : β < 1
  hd : 0 < d
  guard : 2*p*d^2 ≤ p-1

namespace Plateau
variable (K : Plateau)

def s := K.d*K.β/(K.p+K.β)
def U := K.d-K.s

lemma pos : 0 < K.p := zero_lt_one.trans K.hp
lemma sp : 0 < K.s := by
  have := K.hd
  have := K.hb
  have := K.pos
  unfold s
  positivity

lemma balance : K.p*K.s=K.β*K.U := by
  have := K.pos
  have := K.hb
  unfold U s
  field_simp
  ring

lemma up : 0 < K.U := pos_of_mul_pos_right (K.balance ▸ mul_pos K.pos K.sp) K.hb.le

def domain : Set R2 := {x | x 0 ≤ 1 ∧ x 1 ≤ K.U}

lemma cvx_set : Convex ℝ K.domain := by
  intro x hx y hy u v hu hv he
  change x 0 ≤ 1 ∧ x 1 ≤ K.U at hx
  change y 0 ≤ 1 ∧ y 1 ≤ K.U at hy
  simp only [domain,mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_left hx.1 hu,mul_le_mul_of_nonneg_left hy.1 hv]
  · linarith only [congrArg (fun t => t*K.U) he,
      mul_le_mul_of_nonneg_left hx.2 hu,mul_le_mul_of_nonneg_left hy.2 hv]

def f (a b : ℝ) := a^2/2+(K.p-1)*a+K.p*K.s*b
def g (x : R2) : R2 := !₂[x 0+K.p-1,K.p*K.s]

lemma lower (x y : R2) :
    K.f (x 0) (x 1)+⟪K.g x,y-x⟫+0/2*‖y-x‖^2 ≤ K.f (y 0) (y 1) := by
  rw [dot]
  change _ + ((x 0+K.p-1)*(y 0-x 0)+K.p*K.s*(y 1-x 1))+_ ≤ _
  unfold f
  linarith only [sq_nonneg (x 0-y 0)]

lemma lip (x y : R2) : ‖K.g x-K.g y‖ ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm2,norm2]
  change (x 0+K.p-1-(y 0+K.p-1))^2+(K.p*K.s-K.p*K.s)^2 ≤ (x 0-y 0)^2+(x 1-y 1)^2
  linarith only [sq_nonneg (x 1-y 1)]

def smooth : Smooth R2 where
  f x := K.f (x 0) (x 1)
  g := K.g
  lip := K.lip
  grad x := by
    apply grad_of_lower (c:=0) (L:=1) le_rfl zero_lt_one
      (by simpa only [one_mul] using K.lip) _ x
    intro z u
    have h := K.lower z (z+u)
    rw [add_sub_cancel_left] at h
    linarith only [h]

def q (a b : ℝ) := K.s+b-K.d*(1-a)^2
def e (a b : ℝ) := max (K.q a b) 0
def total (a b : ℝ) := K.p/2*(a^2+(K.e a b)^2)
def val (a b : ℝ) := K.total a b-K.f a b
def ds (a b : ℝ) := (K.p-1)*(a-1)+2*K.p*K.d*(1-a)*K.e a b
def du (a b : ℝ) := K.p*(K.e a b-K.s)

def slope (x : R2) : R2 := !₂[K.ds (x 0) (x 1),K.du (x 0) (x 1)]
def prob : Split R2 := ⟨K.smooth,K.domain,fun x => K.val (x 0) (x 1)⟩

lemma formula (x : R2) : K.prob.F x = K.total (x 0) (x 1) := by
  change K.f (x 0) (x 1)+K.val (x 0) (x 1)=_
  rw [val,add_sub_cancel]

lemma range {a b : ℝ} (h : b ≤ K.U) : 0 ≤ K.e a b ∧ K.e a b ≤ K.d := by
  refine ⟨le_max_right _ _,max_le ?_ K.hd.le⟩
  unfold U at h
  unfold q
  linarith only [h,mul_nonneg K.hd.le (sq_nonneg (1-a))]

lemma tangent {a b : ℝ} (hb : b ≤ K.U) (x y : ℝ) :
    K.val a b+K.ds a b*(x-a)+K.du a b*(y-b) ≤ K.val x y := by
  have h := K.range (a:=a) hb
  have hc : 2*K.p*K.d*K.e a b ≤ K.p-1 := by
    apply le_trans _ K.guard
    rw [mul_assoc (2*K.p) K.d,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2 K.hd.le)
      (mul_nonneg zero_le_two K.pos.le)
  have he : 2*K.e a b*(K.q x y-K.q a b) ≤ K.e x y^2-K.e a b^2 := by
    rcases le_total 0 (K.q a b) with hg|hg
    · have hh := mul_le_mul_of_nonneg_left (show K.q x y ≤ K.e x y from le_max_left _ _) hg
      rw [show K.e a b=K.q a b by exact max_eq_left hg]
      linarith only [hh,sq_nonneg (K.e x y-K.q a b)]
    rw [show K.e a b=0 by exact max_eq_right hg]
    linarith only [sq_nonneg (K.e x y)]
  unfold q at he
  unfold val total f ds du
  linarith only [mul_le_mul_of_nonneg_left he K.pos.le,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (x-a))]

theorem support {x : R2} (hx : x ∈ K.domain) : K.prob.Sub x (K.slope x) := by
  intro y _
  rw [dot]
  change K.val (x 0) (x 1)+(K.ds (x 0) (x 1)*(y 0-x 0)+K.du (x 0) (x 1)*(y 1-x 1)) ≤ _
  rw [← add_assoc]
  exact K.tangent hx.2 (y 0) (y 1)

theorem cvx : ConvexOn ℝ K.domain K.prob.r := by
  refine ⟨K.cvx_set,?_⟩
  intro x hx y hy u v hu hv he
  have hz := K.support (K.cvx_set hx hy hu hv he)
  let z := u • x + v • y
  have H : u * ⟪K.slope z,x-z⟫ + v * ⟪K.slope z,y-z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      smul_sub,smul_sub,show u • x-u • z+(v • y-v • z) = z - (u+v) • z by unfold z;module,
      he,one_smul,sub_self,inner_zero_right]
  have hh : u*K.prob.r z+v*K.prob.r z=K.prob.r z := by rw [← add_mul,he,one_mul]
  change K.prob.r z ≤ u * K.prob.r x + v * K.prob.r y
  unfold z at *
  linarith only [hh,H,mul_le_mul_of_nonneg_left (hz x hx) hu,mul_le_mul_of_nonneg_left (hz y hy) hv]

theorem closed : IsClosed K.prob.epi := by
  have hd : IsClosed K.domain :=
    (isClosed_le (show Continuous (fun x : R2 => x 0) by fun_prop) continuous_const).inter
      (isClosed_le (show Continuous (fun x : R2 => x 1) by fun_prop) continuous_const)
  refine (hd.preimage continuous_fst).inter ?_
  exact isClosed_le (show Continuous (fun w : R2 × ℝ => K.val (w.1 0) (w.1 1)) by
      unfold val f total e q; fun_prop) continuous_snd

theorem normal {x v : R2} (hx : x ∈ K.domain) (hv : K.prob.Sub x v) {z : R2} (hz : z ∈ K.domain) :
    ⟪v,z-x⟫ ≤ ⟪K.slope x,z-x⟫ := by
  let y (t : ℝ) := (1-t) • x + t • z
  have hy : y 0 = x := by simp [y]
  have ca : ContinuousAt (fun t => ⟪K.slope (y t),z-x⟫) 0 := by
    simp only [dot]
    change ContinuousAt (fun t => K.ds (y t 0) (y t 1) * _ + K.du (y t 0) (y t 1) * _) 0
    have cy : Continuous y := by unfold y; fun_prop
    unfold ds du e q
    fun_prop
  have h := ca.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [hy] at h
  apply ge_of_tendsto h
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hm : y t ∈ K.domain := K.cvx_set hx hz (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  have lo := hv (y t) hm
  have hi := K.support hm x hx
  rw [show y t-x=t • (z-x) by unfold y;module,real_inner_smul_right] at lo
  rw [show x-y t=-(t • (z-x)) by unfold y;module,inner_neg_right,real_inner_smul_right] at hi
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [lo,hi]

lemma norm_increase {x v : R2} (hx : x ∈ K.domain) (hv : K.prob.Sub x v) :
    (x 0+K.p-1+K.ds (x 0) (x 1))^2 + (K.p*K.s+K.du (x 0) (x 1))^2 ≤
      ‖K.prob.f.g x+v‖^2 := by
  rw [norm2]
  change _ ≤ (x 0+K.p-1+v 0)^2+(K.p*K.s+v 1)^2
  refine add_le_add (Tilt.normal_sq hx.1 ?_ ?_) ?_
  · intro e
    rw [e]
    unfold ds
    linarith only [K.pos]
  · intro r hr
    have h := K.normal hx hv (z := !₂[r,x 1]) ⟨hr,hx.2⟩
    rw [dot,dot] at h
    change v 0*(r-x 0)+v 1*(x 1-x 1) ≤ K.ds (x 0) (x 1)*(r-x 0)+K.du (x 0) (x 1)*(x 1-x 1) at h
    simpa only [sub_self,mul_zero,add_zero] using h
  · have h := K.normal hx hv (z := !₂[x 0,x 1-1]) ⟨hx.1,show x 1-1 ≤ K.U by linarith [hx.2]⟩
    rw [dot,dot] at h
    change v 0*(x 0-x 0)+v 1*(x 1-1-x 1) ≤
      K.ds (x 0) (x 1)*(x 0-x 0)+K.du (x 0) (x 1)*(x 1-1-x 1) at h
    apply pow_le_pow_left₀ _ (by linarith only [h]) 2
    unfold du
    linarith only [mul_nonneg K.pos.le (K.range (a:=x 0) hx.2).1]

lemma flat {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ K.U) : K.e a b=0 := by
  unfold e q
  apply max_eq_right
  unfold U at hb
  linarith only [hb,mul_le_mul_of_nonneg_left (show 1 ≤ (1-a)^2 by nlinarith) K.hd.le]

theorem data : K.prob.Data K.p 0 := by
  refine ⟨K.pos,K.lower,K.cvx,K.closed,?_,?_⟩
  · intro x _
    rw [K.formula]
    unfold total
    have := K.pos
    positivity
  intro x hx v hv
  refine le_trans ?_ (K.norm_increase hx hv)
  rw [K.formula]
  unfold total ds du
  rcases le_total (x 0) 0 with ha|ha
  · rw [K.flat ha hx.2]
    exact le_of_eq (by ring)
  let a := x 0
  let b := x 1
  let u := 2*K.p*K.d*(1-a)*K.e a b
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg zero_le_two K.pos.le) K.hd.le) (sub_nonneg.mpr hx.1))
      (K.range hx.2).1
  have h := mul_nonneg (mul_nonneg K.pos.le ha) hu
  have h' := sq_nonneg u
  unfold u a b at h h'
  linarith only [h,h']

theorem zero {b : ℝ} (h : b ≤ K.U) : (!₂[0,b] : R2) ∈ K.prob.D ∧ K.prob.F !₂[0,b]=0 := by
  refine ⟨⟨show (0:ℝ) ≤ 1 from zero_le_one,h⟩,?_⟩
  rw [K.formula]
  change K.total 0 b=0
  simp [total,K.flat le_rfl h]

end Plateau
#print axioms Plateau.data
end PL01.Family.PG
