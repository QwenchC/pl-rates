import Family.PGQuadratic
/-! A rotated rank-one total Hessian realizes the noncommuting negative mode for p ≥ 1. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

structure RankOne where
  p : ℝ
  k : ℝ
  r : ℝ
  s : ℝ
  c : ℝ
  hp : 1 ≤ p
  hk : 0 ≤ k
  hk' : k ≤ 1
  hr : r^2=p-1
  hs : p*s^2=k
  hc : c^2=1+s^2

namespace RankOne
variable (K : RankOne)
def ofReal {p k : ℝ} (hp : 1 ≤ p) (hk : 0 ≤ k) (hk' : k ≤ 1) : RankOne where
  p:=p
  k:=k
  r:=√(p-1)
  s:=√(k/p)
  c:=√(1+(√(k/p))^2)
  hp:=hp
  hk:=hk
  hk':=hk'
  hr:=Real.sq_sqrt (sub_nonneg.mpr hp)
  hs:=by
    have := zero_lt_one.trans_le hp
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ this.ne']
  hc:=Real.sq_sqrt (by positivity)

def n : R2 := !₂[K.r*K.s,-K.c]
def m : R2 := !₂[K.r*K.c,-K.s]
lemma nn : ‖K.n‖^2=1+K.k := by
  rw [norm2]
  change (K.r*K.s)^2+(-K.c)^2=_
  rw [mul_pow,K.hr,neg_sq,K.hc]
  linarith only [K.hs]
lemma mm : ‖K.m‖^2=K.p-1+K.k := by
  rw [norm2]
  change (K.r*K.c)^2+(-K.s)^2=_
  rw [mul_pow,K.hr,K.hc]
  linarith only [K.hs]

def f (x : R2) := (‖x‖^2-⟪K.n,x⟫^2)/2
def g (x : R2) := x-⟪K.n,x⟫ • K.n

lemma lip (x y : R2) : ‖K.g x-K.g y‖ ≤ ‖x-y‖ := by
  have e : K.g x-K.g y=x-y-⟪K.n,x-y⟫ • K.n := by
    unfold g
    rw [inner_sub_right,sub_smul]
    abel
  rw [e]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real _ (_ • K.n),real_inner_smul_right,real_inner_comm,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,K.nn]
  linarith only [mul_nonneg (sub_nonneg.mpr K.hk') (sq_nonneg ⟪x-y,K.n⟫)]

lemma lower (x y : R2) : K.f x+⟪K.g x,y-x⟫+(-K.k)/2*‖y-x‖^2 ≤ K.f y := by
  have h := real_inner_mul_inner_self_le K.n (y-x)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,K.nn] at h
  have he := norm_add_sq_real x (y-x)
  rw [add_sub_cancel] at he
  unfold g f
  rw [inner_sub_left,real_inner_smul_left]
  rw [inner_sub_right] at h
  rw [inner_sub_right (𝕜:=ℝ) K.n]
  linarith only [h,he]

def smooth : Smooth R2 where
  f := K.f
  g := K.g
  lip := K.lip
  grad x := by
    apply grad_of_lower (c:=K.k/2) (L:=1) (div_nonneg K.hk zero_le_two) zero_lt_one
      (by simpa only [one_mul] using K.lip) _ x
    intro z u
    have h := K.lower z (z+u)
    rw [add_sub_cancel_left] at h
    linarith only [h]

def reg (x : R2) := ⟪K.m,x⟫^2/2
def J : Split R2 := ⟨K.smooth,univ,K.reg⟩

lemma total (x : R2) : K.J.F x=K.p/2*(x 0)^2 := by
  change K.f x+K.reg x=_
  rw [f,reg,norm2,dot,dot]
  change ((x 0)^2+(x 1)^2-(K.r*K.s*x 0+(-K.c)*x 1)^2)/2+
      (K.r*K.c*x 0+(-K.s)*x 1)^2/2=_
  linear_combination (K.r^2*(x 0)^2/2-(x 1)^2/2)*K.hc + (x 0)^2/2*K.hr

lemma grad (x : R2) : K.g x+⟪K.m,x⟫ • K.m = !₂[K.p*x 0,0] := by
  unfold g
  rw [dot,dot]
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  fin_cases i
  · change x 0-(K.r*K.s*x 0+(-K.c)*x 1)*(K.r*K.s)+
        (K.r*K.c*x 0+(-K.s)*x 1)*(K.r*K.c)=K.p*x 0
    linear_combination K.r^2*x 0*K.hc+x 0*K.hr
  · change x 1-(K.r*K.s*x 0+(-K.c)*x 1)*(-K.c)+
        (K.r*K.c*x 0+(-K.s)*x 1)*(-K.s)=0
    linear_combination -(x 1)*K.hc

lemma reg_sub (x : R2) : K.J.Sub x (⟪K.m,x⟫ • K.m) := by
  intro y _
  rw [real_inner_smul_left,inner_sub_right]
  change K.reg x+_ ≤ K.reg y
  unfold reg
  linarith only [sq_nonneg (⟪K.m,y⟫-⟪K.m,x⟫)]

lemma reg_grad (x v : R2) (hv : K.J.Sub x v) : v=⟪K.m,x⟫ • K.m := by
  have he (z : R2) : 0 ≤ ⟪⟪K.m,x⟫ • K.m-v,z⟫ := by
    apply along_line (C:=⟪K.m,z⟫^2/2)
    intro t _ _
    have h := hv (x+t • z) (mem_univ _)
    rw [add_sub_cancel_left,real_inner_smul_right] at h
    change K.reg x+_ ≤ K.reg (x+t • z) at h
    unfold reg at h
    rw [inner_add_right,real_inner_smul_right] at h
    rw [inner_sub_left,real_inner_smul_left]
    linarith only [h]
  have h := he (v-⟪K.m,x⟫ • K.m)
  rw [← neg_sub v _,inner_neg_left,real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (neg_nonneg.mp h) (sq_nonneg _))))

theorem data : K.J.Data K.p (-K.k) := by
  refine ⟨zero_lt_one.trans_le K.hp,K.lower,⟨convex_univ,?_⟩,?_,?_,?_⟩
  · intro x _ y _ a b ha hb he
    change K.reg (a • x+b • y) ≤ a*K.reg x+b*K.reg y
    have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (⟪K.m,x⟫-⟪K.m,y⟫))
    unfold reg
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rw [show b=1-a by linarith] at h ⊢
    linarith only [h]
  · simp only [Split.epi,J,mem_univ,true_and]
    exact isClosed_le (show Continuous (fun x : R2 × ℝ => K.reg x.1) by
      unfold reg;fun_prop) continuous_snd
  · intro x _
    rw [K.total]
    have := zero_lt_one.trans_le K.hp
    positivity
  intro x _ v hv
  rw [K.reg_grad x v hv,K.total]
  change _ ≤ ‖K.g x+_‖^2
  rw [K.grad,norm2]
  change _ ≤ (K.p*x 0)^2+(0:ℝ)^2
  exact le_of_eq (by ring)

theorem step {β : ℝ} (hb : 0 < β) (x : R2) :
    ∃ y, K.J.Update β x y ∧
      K.J.F y=(((β+K.k)*(1-β))/(β*(K.p-1+β+K.k)))^2*K.J.F x := by
  let v : R2 := !₂[K.p*x 0,0]
  let d := β+‖K.m‖^2
  have hd : 0 < d := by unfold d;positivity
  let a := ⟪K.m,v⟫/d
  let w := β⁻¹ • (v-a • K.m)
  have he : ⟪K.m,w⟫=a := by
    unfold w
    rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    have h0 : a*(β+‖K.m‖^2)=⟪K.m,v⟫ := div_mul_cancel₀ _ hd.ne'
    field_simp
    linarith only [h0]
  refine ⟨x-w,?_,?_⟩
  · apply Split.Update.of_sub hb.le (mem_univ _) (mem_univ _)
    rw [sub_sub_cancel]
    have h : β • w-K.J.f.g x=⟪K.m,x-w⟫ • K.m := by
      rw [inner_sub_right,he,show β • w=v-a • K.m by
        exact smul_inv_smul₀ hb.ne' _]
      change v-_ - K.g x=_
      have hg : K.g x+⟪K.m,x⟫ • K.m=v := K.grad x
      rw [← hg,sub_smul]
      abel
    rw [h]
    exact K.reg_sub _
  · have hw : w 0=(β*K.p+K.k)/(β*(K.p-1+β+K.k))*x 0 := by
      have hd' : 0 < K.p-1+β+K.k := by
        have := sub_nonneg.mpr K.hp
        have := K.hk
        positivity
      have hdm : d=K.p-1+β+K.k := by unfold d;rw [K.mm];ring
      have hm := K.mm
      rw [norm2] at hm
      have h0 : K.p*(d-(K.m 0)^2)=β*K.p+K.k := by
        rw [hdm]
        have h' : (K.m 1)^2=K.s^2 := neg_sq K.s
        linarith only [K.hs,congrArg (fun t => K.p*t) hm,congrArg (fun t => K.p*t) h']
      simp only [w,a,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,dot]
      change β⁻¹*(K.p*x 0-(K.m 0*(K.p*x 0)+K.m 1*0)/d*K.m 0)=_
      rw [← hdm]
      field_simp
      linarith only [congrArg (fun t => t*x 0) h0]
    rw [K.total,K.total,PiLp.sub_apply,hw]
    have hd' : 0 < K.p-1+β+K.k := by
      have := sub_nonneg.mpr K.hp
      have := K.hk
      positivity
    field_simp
    ring

theorem model : ∃ J : Split R2, J.Data K.p (-K.k) ∧ J.F 0=0 ∧
    0 < J.F !₂[1,0] ∧ ∀ β, 0 < β → ∀ x, ∃ y, J.Update β x y ∧
      J.F y=(((β+K.k)*(1-β))/(β*(K.p-1+β+K.k)))^2*J.F x := by
  refine ⟨K.J,K.data,by simp [K.total],?_,fun _ hb x => K.step hb x⟩
  rw [K.total]
  change 0 < K.p/2*(1:ℝ)^2
  have := zero_lt_one.trans_le K.hp
  positivity

end RankOne
#print axioms RankOne.data
#print axioms RankOne.model
end PL01.Family.PG
