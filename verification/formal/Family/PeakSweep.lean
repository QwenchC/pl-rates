import Family.PeakFrame
/-! Every tight step in the open critical branch determines its arc and exposes a face. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}
variable {z : ℝ}
theorem Peak.all_contacts (H : Peak κ z F x y)
    (C : Barrier g κ w τ c b₀) (D : C.EndData (critical κ z))
    (hg : g=F.g x) (hl : 0 < D.l) (hq : ∀ t ∈ Ioc (0:ℝ) τ, 0 < C.q t)
    (hZ : C.Z τ= -((critical κ z) • F.g x)-F.g y)
    (hval : 2*κ.a*F.f x=w^2+κ.a*‖F.g x‖^2) (hr : (w-κ.a*τ)^2=(rho κ z)^2*w^2)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) :
    TopQuad F (center F x (C.Z s)) ((w-κ.a*s)^2/κ.a) := by
  subst g
  have ha := κ.ha
  have heq : (w-κ.a*τ)^2/κ.a+‖F.g y‖^2=2*F.f y := by
    rw [hr,H.hit,H.active.1]
    field_simp
    linear_combination -(rho κ z)^2*hval
  obtain ⟨b,hb,hqb⟩ := C.margin hq hs
  let Ky := |errorAt F x y τ|
  let K := 2*(D.err+Ky)
  have hm : 0 < D.l*b := mul_pos hl hb
  intro pt
  let A (o : E) := 2*F.f pt-((w-κ.a*s)^2/κ.a+‖pt-center F x o‖^2)
  apply sub_nonpos.mp
  change A (C.Z s) ≤ 0
  apply near_point (K:=K+(D.err+Ky)/(D.l*b)) (L:=|errorAt F x pt s|) (by unfold A center;fun_prop)
  intro ε he he'
  obtain ⟨η,hη,hη',⟨Y⟩⟩ := full_cones H.lower C.time C.stop hval H.pl he he'
  refine ⟨Y.Y s,?_,?_⟩
  · have h1 := (Y.atTime (right_mem_Icc.mpr C.time.le)).at_point C.time hη hη' he' y
    change ‖errorVec F (center F x (Y.Y τ)) y‖^2/2 ≤
      delta F (center F x (Y.Y τ)) ((w-κ.a*τ)^2/κ.a) y + ε*Ky at h1
    have hv : errorVec F (center F x (Y.Y τ)) y = Y.Y τ-C.Z τ := by
      rw [errorVec,hZ,H.move,center,step];module
    have ho : y-center F x (Y.Y τ)= -(Y.Y τ+(critical κ z) • F.g x) := by rw [H.move,center,step];module
    have hz : C.Z τ+(critical κ z) • F.g x= -F.g y := by rw [hZ];abel
    rw [hv,delta,ho,norm_neg] at h1
    have h2 := C.distance D (Y:=Y.toWalk) le_rfl he
    rw [hz,norm_neg] at h2
    have ht : ‖Y.Y τ-C.Z τ‖^2 ≤ ε*K := by
      unfold K
      linarith only [h1,h2,heq]
    have h3 := C.retained_distance D hs hb.le hqb Y.toWalk he
    rw [hz,norm_neg] at h3
    have h4 : -ε*τ^2 ≤ gap κ (F.g x) w τ (Y.Y τ) := by
      unfold gap
      linarith only [Y.obs τ (right_mem_Icc.mpr C.time.le)]
    rw [mul_add,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hm]
    unfold Barrier.EndData.err
    linarith only [h1,h3,heq,mul_le_mul_of_nonneg_left ht hm.le,mul_le_mul_of_nonneg_left h4 D.jp,
      sq_nonneg ‖Y.Y τ-C.Z τ‖]
  · have hz := (Y.atTime (Ioc_subset_Icc_self hs)).at_point hs.1 hη hη' he' pt
    change ‖errorVec F (center F x (Y.Y s)) pt‖^2/2 ≤
      delta F (center F x (Y.Y s)) ((w-κ.a*s)^2/κ.a) pt + _ at hz
    unfold A
    unfold delta at hz
    linarith only [hz,sq_nonneg ‖errorVec F (center F x (Y.Y s)) pt‖]

theorem Peak.sweep (H : Peak κ z F x y) (hw : 0 < w) (he : M z*w=‖F.g x‖)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (H.arc.time w)) :
    TopQuad F (center F x (H.arc.Z H.frame w s)) ((w-κ.a*s)^2/κ.a) := by
  let C := H.arc
  let B := C.barrier H.frame hw zero_lt_one
  let D := C.terminal H.frame hw zero_lt_one
  have hg : (1:ℝ) • C.g H.frame w=F.g x := by rw [one_smul];exact H.aligned he
  have hZ : B.Z (C.time w)= -((critical κ z) • F.g x)-F.g y := by
    change (1:ℝ) • C.Z H.frame w (C.time w) = _
    rw [one_smul];exact H.termination hw he
  have hl : 0 < D.l := by
    have hb := C.Bpos hw (t:=C.time w) ⟨C.time_pos hw,le_rfl⟩
    have ht := C.tangent
    have hz := C.base
    have hr := C.rpos
    have hw' := C.wt hw (t:=C.time w) le_rfl
    change 0 < C.L w
    unfold Pattern.L
    positivity
  have hq (t : ℝ) (ht : t ∈ Ioc (0:ℝ) (C.time w)) : 0 < B.q t :=
    div_pos (C.sin_pos hw ht) (C.X_pos H.frame hw ht)
  have hr : (w-κ.a*C.time w)^2=(rho κ z)^2*w^2 := by rw [C.final_w,mul_pow];rfl
  have h := H.all_contacts B D hg hl hq hZ (H.value he) hr hs
  have hv : B.Z s=C.Z H.frame w s := one_smul ℝ _
  rw [hv] at h
  exact h

namespace Peak
variable (H : Peak κ z F x y)
include H

lemma at_origin (hw : 0 < w) (he : M z*w=‖F.g x‖) :
    ⟪F.g x,H.arc.T H.frame w 0⟫ = -w := by
  let C := H.arc
  rw [← H.aligned he, C.start_frame H.frame,Pattern.T,C.ang_start hw,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    H.frame.Tnorm,real_inner_comm (H.frame.T _),H.frame.TN]
  ring

lemma tangent (hw : 0 < w) (he : M z*w=‖F.g x‖) {v : E}
    (hv : 2*F.f (x+v)=2*F.f x+2*⟪F.g x,v⟫+‖v‖^2) :
    ⟪v,H.arc.T H.frame w 0⟫ ≤ 0 := by
  let C := H.arc
  let J (t : ℝ) := (w-κ.a*t)^2/κ.a+‖F.g x+v-C.Z H.frame w t‖^2
  have ha := κ.ha
  have hm : J 0=2*F.f (x+v) := by
    rw [hv]
    unfold J
    rw [C.Z_start H.frame hw,sub_zero,norm_add_sq_real]
    field_simp
    linarith only [H.value he]
  have hmin : IsMinOn J (Icc 0 (C.time w)) 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw [h];exact le_refl (J t)
    have hq := H.sweep hw he ⟨h,ht.2⟩ (x+v)
    rw [show x+v-center F x (C.Z H.frame w t)=F.g x+v-C.Z H.frame w t by unfold center;abel] at hq
    exact hm.le.trans hq
  have ht := C.time_pos hw
  have hp : HasDerivAt (fun t => w-κ.a*t) (-κ.a) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul κ.a).const_sub w
  have hd := (((hp.pow 2).div_const κ.a).hasDerivWithinAt (s:=Icc 0 (C.time w))).add
    (((C.ZderOn H.frame hw (left_mem_Icc.mpr ht.le)).const_sub (F.g x+v)).norm_sq)
  have h0 := right_test (le_refl _) ht hd hmin
  have hg : ⟪F.g x,C.T H.frame w 0⟫ = -w := H.at_origin hw he
  simp only [C.Z_start H.frame hw,sub_zero,mul_zero,inner_neg_right,inner_add_left,
    hg,show 2-1=1 by rfl,pow_one,Nat.cast_ofNat] at h0
  field_simp at h0
  change ⟪v,C.T H.frame w 0⟫ ≤ 0
  linarith only [h0]


lemma face {v : E} (hv : 2*F.f (x+v)=2*F.f x+2*⟪F.g x,v⟫+‖v‖^2) :
    0 ≤ (sin H.arc.sumAng-z*cos H.arc.sumAng)*rho κ z*⟪v,F.g x⟫+z*⟪v,F.g y⟫ := by
  obtain ⟨w,hw,he⟩ := H.exists_scale
  have h := H.tangent hw he hv
  rw [Pattern.T,Pattern.ang_start _ hw,Axes.T,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,cos_arctan,sin_arctan] at h
  change -(1/M z)*⟪v,‖F.g x‖⁻¹ • F.g x⟫+
    (z/M z)*⟪v,(rho κ z*sin H.arc.sumAng*‖F.g x‖)⁻¹ •
      ((rho κ z*cos H.arc.sumAng) • F.g x-F.g y)⟫ ≤ 0 at h
  have hm := Mpos z
  have hx := H.pos_grad
  have hr := rho_pos κ z
  have hs := H.arc.sin_sum
  rw [real_inner_smul_right,real_inner_smul_right,inner_sub_right,real_inner_smul_right] at h
  field_simp at h
  linarith only [h]

end Peak
#print axioms Peak.sweep
#print axioms Peak.face
end PL01.Family
