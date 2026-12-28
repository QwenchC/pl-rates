import Family.IPCross
import Family.OPlay
/-! An explicit rational two-branch method and the coefficients of its certificate. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Coin

open Interp Oracle

/-- Four algorithm coefficients and four prices. The two probes use
1+h and 1+d. The output coefficients are 1+h+r and b for either branch. -/
structure Params where
  h : ℝ
  d : ℝ
  b : ℝ
  r : ℝ
  u : ℝ
  v : ℝ
  θ : ℝ
  μ : ℝ

def Params.mass (q : Params) (a : ℝ) := q.u+q.v+a

def Params.gain (q : Params) (a t : ℝ) :=
  2*(q.mass a)^2-4*(q.mass a)^3*t^2

/-- Cross-term identities, with a reserve price t² on the initial gradient. -/
structure Prices (q : Params) (a t : ℝ) : Prop where
  aa : q.u^2+t*q.u*q.d+t^2 ≤ 1/2
  bb : q.v^2-t*q.u ≤ 1
  cc : a^2=1/2
  ab : 2*q.u*q.v+t*(q.u*(1-q.d)+a*(q.h-q.d)) = q.h
  ac : 2*q.u*a-t*a*(q.h-q.d) = q.r
  bc : 2*q.v*a=q.b-1
  ap : q.u*(2*q.θ+t)=q.μ*q.d
  bp : 2*q.v*q.θ-t*(q.u+a)=q.μ
  cp : a*(2*q.θ+t)=q.b/4
  pp : 0 ≤ q.μ-q.θ^2-3/32*q.b^2
  ma : 0 ≤ a
  mu : 0 ≤ q.u
  mv : 0 ≤ q.v-q.θ
  mt : 0 ≤ q.θ
  pos : 0 < t
  posμ : 0 ≤ q.μ
  l : 0 ≤ 1+t*q.u-q.μ
  l' : 0 ≤ 1-t*a
  e : 0 ≤ q.μ-t*(q.mass a-q.θ)
  d : q.d ∈ Icc 0 1

namespace Scheme

variable {a t : ℝ}

def u (a t : ℝ) := a-a*t/2-2*t^2
def v (a t : ℝ) := 1+a*t/2-t^2/2
def b (a t : ℝ) := 1+2*a*v a t
def θ (a t : ℝ) := a*b a t/4-t/2
def μ (a t : ℝ) := 2*v a t*θ a t-t*(u a t+a)
def d (a t : ℝ) := u a t*(2*θ a t+t)/μ a t
def h (a t : ℝ) := (2*u a t*v a t+t*(u a t*(1-d a t)-a*d a t))/(1-t*a)
def r (a t : ℝ) := 2*u a t*a-t*a*(h a t-d a t)

def scheme (a t : ℝ) : Params :=
  ⟨h a t,d a t,b a t,r a t,u a t,v a t,θ a t,μ a t⟩

structure Short (a t : ℝ) : Prop where
  root : a^2=1/2
  lo : 0.707 ≤ a
  hi : a ≤ 0.708
  pos : 0 < t
  tiny : t ≤ 1/100

namespace Short
variable (z : Short a t)
include z

lemma ap : 0 < a := by linarith only [z.lo]

lemma ta : t*a < 1 := by
  linarith only [mul_le_mul_of_nonneg_left z.hi z.pos.le,z.tiny]

lemma t2 : t^2 ≤ t/100 := by
  linarith only [mul_le_mul_of_nonneg_left z.tiny z.pos.le]

lemma u_box : u a t ∈ Icc 0.70 a := by
  unfold u
  constructor
  · linarith only [z.tiny,z.t2,z.lo,mul_le_mul_of_nonneg_left z.hi z.pos.le]
  · linarith only [mul_pos z.ap z.pos,sq_nonneg t]

lemma v_box : v a t ∈ Icc 1 1.004 := by
  unfold v
  constructor
  · linarith only [z.t2,mul_le_mul_of_nonneg_left z.lo z.pos.le,z.pos]
  · linarith only [sq_nonneg t,z.tiny,mul_le_mul_of_nonneg_left z.hi z.pos.le]

lemma b_box : b a t ∈ Icc 2.41 2.43 := by
  unfold b
  constructor
  · linarith only [z.lo,mul_le_mul_of_nonneg_left z.v_box.1 z.ap.le]
  · linarith only [z.hi,mul_le_mul_of_nonneg_left z.v_box.2 z.ap.le]

lemma θ_box : θ a t ∈ Icc 0.41 0.44 := by
  unfold θ
  constructor
  · linarith only [z.lo,z.tiny,mul_le_mul_of_nonneg_left z.b_box.1 z.ap.le]
  · linarith only [z.hi,z.pos,mul_le_mul_of_nonneg_left z.b_box.2 z.ap.le]

lemma μ_box : μ a t ∈ Icc 0.8 0.9 := by
  have hp : 0 < θ a t := by linarith only [z.θ_box.1]
  unfold μ
  constructor
  · linarith only [mul_le_mul_of_nonneg_right z.v_box.1 hp.le,z.θ_box.1,z.tiny,
      mul_le_mul_of_nonneg_left (z.u_box.2.trans z.hi) z.pos.le,
      mul_le_mul_of_nonneg_left z.hi z.pos.le]
  · linarith only [mul_le_mul_of_nonneg_right z.v_box.2 hp.le,z.θ_box.2,
      mul_pos z.pos z.ap,mul_le_mul_of_nonneg_left z.u_box.1 z.pos.le,z.pos]

lemma μp : 0 < μ a t := by linarith only [z.μ_box.1]

lemma d_box : d a t ∈ Icc 0 (a+2*t) := by
  have hp : 0 < θ a t := by linarith only [z.θ_box.1]
  have hu : 0 < u a t := by linarith only [z.u_box.1]
  refine ⟨div_nonneg (mul_nonneg hu.le (by have := z.pos; positivity)) z.μp.le,?_⟩
  rw [d,div_le_iff₀ z.μp]
  have hx : u a t - v a t*a ≤ -0.35*t := by
    rw [u]
    linarith only [mul_le_mul_of_nonneg_left z.v_box.1 z.ap.le,
      mul_le_mul_of_nonneg_left z.lo z.pos.le,z.pos,sq_nonneg t]
  have hy : u a t+a*u a t+a^2 ≤ 1.71 := by
    linarith only [z.hi,z.u_box.2,z.root,mul_le_mul_of_nonneg_left z.u_box.2 z.ap.le]
  have hc := mul_le_mul_of_nonneg_left z.μ_box.1 z.pos.le
  unfold μ at hc ⊢
  linarith only [mul_le_mul_of_nonneg_left hx hp.le,
    mul_le_mul_of_nonneg_left z.θ_box.1 z.pos.le,mul_le_mul_of_nonneg_left hy z.pos.le,hc,z.pos]


lemma aa_bound : (u a t)^2+t*u a t*d a t+t^2 ≤ 1/2 := by
  have hy : (a/2+2*t)^2 ≤ 0.15 := by
    nlinarith only [z.ap,z.hi,z.pos,z.tiny]
  have hc := mul_le_mul_of_nonneg_left
    (mul_le_mul z.u_box.2 z.d_box.2 z.d_box.1 z.ap.le) z.pos.le
  unfold u at hc ⊢
  linarith only [hc,z.root,mul_le_mul_of_nonneg_right hy (sq_nonneg t),
    mul_le_mul_of_nonneg_right z.lo (sq_nonneg t),sq_nonneg t]

lemma bb_bound : (v a t)^2-t*u a t ≤ 1 := by
  have hy : (a/2-t/2)^2 ≤ 0.15 := by
    nlinarith only [z.lo,z.hi,z.pos,z.tiny]
  unfold u v
  have ht := mul_le_mul_of_nonneg_left z.tiny (sq_nonneg t)
  linarith only [ht,mul_le_mul_of_nonneg_right hy (sq_nonneg t),
     mul_le_mul_of_nonneg_right z.hi (sq_nonneg t),sq_nonneg t]

theorem prices : Prices (scheme a t) a t := by
  refine ⟨z.aa_bound,z.bb_bound,z.root,?_,rfl,?_,?_,rfl,?_,?_,z.ap.le,?_,?_,?_,z.pos,
     z.μp.le,?_,sub_nonneg.mpr z.ta.le,?_,z.d_box.1,?_⟩
  · simp only [scheme]
    have hh := div_mul_cancel₀ (2*u a t*v a t+t*(u a t*(1-d a t)-a*d a t))
      (sub_pos.mpr z.ta).ne'
    unfold h
    linarith only [hh]
  · simp only [scheme,b];ring
  · simp only [scheme,d]
    rw [mul_div_cancel₀ _ z.μp.ne']
  · simp only [scheme,θ]
    linarith only [congrArg (fun x => x*b a t) z.root]
  · simp only [scheme]
    have hj : (θ a t)^2 ≤ 0.44^2 := by nlinarith only [z.θ_box.1,z.θ_box.2]
    have hb : (b a t)^2 ≤ 2.43^2 := by nlinarith only [z.b_box.1,z.b_box.2]
    linarith only [z.μ_box.1,hj,hb]
  · simp only [scheme];linarith only [z.u_box.1]
  · simp only [scheme];linarith only [z.v_box.1,z.θ_box.2]
  · simp only [scheme];linarith only [z.θ_box.1]
  · simp only [scheme]
    linarith only [z.μ_box.2,z.pos,mul_le_mul_of_nonneg_left z.u_box.1 z.pos.le]
  · simp only [Params.mass,scheme]
    have he : u a t+v a t+a-θ a t ≤ 3 := by
      linarith only [z.u_box.2,z.v_box.2,z.hi,z.θ_box.1]
    linarith only [z.μ_box.1,z.tiny,mul_le_mul_of_nonneg_left he z.pos.le]
  · simp only [scheme];linarith only [z.d_box.2,z.hi,z.tiny]

omit z in
lemma mass_eq (a t : ℝ) : (scheme a t).mass a = 1+2*a-5/2*t^2 := by
  simp only [Params.mass,scheme,u,v]
  ring


lemma mass_bounds : (scheme a t).mass a ∈ Icc 2 2.42 := by
  rw [mass_eq]
  constructor <;> linarith only [z.lo,z.hi,z.tiny,z.t2,sq_nonneg t]

lemma step : 2*(scheme a t).mass a*t^2 ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact mul_nonneg (by linarith only [z.mass_bounds.1]) (sq_nonneg _)
  · linarith only [mul_le_mul_of_nonneg_right z.mass_bounds.2 (sq_nonneg t),z.t2,z.tiny]

lemma gain : (scheme a t).gain a t ∈ Icc (6+8*a-82*t^2) 12 := by
  have hn : 0 ≤ (scheme a t).mass a := by linarith only [z.mass_bounds.1]
  have hm := pow_le_pow_left₀ hn z.mass_bounds.2 3
  have hg := pow_le_pow_left₀ hn z.mass_bounds.2 2
  unfold Params.gain
  constructor
  · have hh := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
    rw [mass_eq] at hh ⊢
    linarith only [hh,z.root,mul_le_mul_of_nonneg_right z.hi (sq_nonneg t),
      sq_nonneg t,sq_nonneg (t^2)]
  · linarith only [hg,mul_nonneg (pow_nonneg hn 3) (sq_nonneg t)]

lemma gain_pos : 0 < (scheme a t).gain a t := by
  linarith only [z.gain.1,z.lo,z.t2,z.tiny]
end Short
end Scheme
