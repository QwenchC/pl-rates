import Family.Alignment
/-! Tightness forces the entire family of upper quadratics along the explicit arc. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

theorem all_contacts (H : Tight κ F x y)
    (C : Barrier g κ w τ c b₀) (D : C.EndData κ.d)
    (hg : g=F.g x) (hl : 0 < D.l) (hq : ∀ t ∈ Ioc (0:ℝ) τ, 0 < C.q t)
    (hZ : C.Z τ= -(κ.d • F.g x)-F.g y)
    (hval : 2*κ.a*F.f x=w^2+κ.a*‖F.g x‖^2) (hr : (w-κ.a*τ)^2=κ.Q*w^2)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) τ) :
    TopQuad F (center F x (C.Z s)) ((w-κ.a*s)^2/κ.a) := by
  subst g
  have ha := κ.ha
  have heq : (w-κ.a*τ)^2/κ.a+‖F.g y‖^2=2*F.f y := by
    rw [hr,H.hit,H.active.1]
    field_simp
    linear_combination -κ.Q*hval
  obtain ⟨b,hb,hqb⟩ := C.margin hq hs
  let Ky := |errorAt F x y τ|
  let K := 2*(D.err+Ky)
  have hm : 0 < D.l*b := mul_pos hl hb
  intro z
  let A (o : E) := 2*F.f z-((w-κ.a*s)^2/κ.a+‖z-center F x o‖^2)
  apply sub_nonpos.mp
  change A (C.Z s) ≤ 0
  apply near_point (K:=K+(D.err+Ky)/(D.l*b)) (L:=|errorAt F x z s|) (by unfold A center;fun_prop)
  intro ε he he'
  obtain ⟨η,hη,hη',⟨Y⟩⟩ := full_cones H.lower C.time C.stop hval H.pl he he'
  refine ⟨Y.Y s,?_,?_⟩
  · have h1 := (Y.atTime (right_mem_Icc.mpr C.time.le)).at_point C.time hη hη' he' y
    change ‖errorVec F (center F x (Y.Y τ)) y‖^2/2 ≤
      delta F (center F x (Y.Y τ)) ((w-κ.a*τ)^2/κ.a) y + ε*Ky at h1
    have hv : errorVec F (center F x (Y.Y τ)) y = Y.Y τ-C.Z τ := by
      rw [errorVec,hZ,H.move,center,step];module
    have ho : y-center F x (Y.Y τ)= -(Y.Y τ+κ.d • F.g x) := by rw [H.move,center,step];module
    have hz : C.Z τ+κ.d • F.g x= -F.g y := by rw [hZ];abel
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
  · have hz := (Y.atTime (Ioc_subset_Icc_self hs)).at_point hs.1 hη hη' he' z
    change ‖errorVec F (center F x (Y.Y s)) z‖^2/2 ≤
      delta F (center F x (Y.Y s)) ((w-κ.a*s)^2/κ.a) z + _ at hz
    unfold A
    unfold delta at hz
    linarith only [hz,sq_nonneg ‖errorVec F (center F x (Y.Y s)) z‖]

theorem Tight.sweep (H : Tight κ F x y) (hw : 0 < w) (he : M (starZ κ)*w=‖F.g x‖)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) ((zig κ).time w)) :
    TopQuad F (center F x ((zig κ).Z H.frame w s)) ((w-κ.a*s)^2/κ.a) := by
  let C := zig κ
  let B := C.barrier H.frame hw zero_lt_one
  let D := C.terminal H.frame hw zero_lt_one
  have hg : (1:ℝ) • C.g H.frame w=F.g x := by rw [one_smul];exact H.aligned he
  have hZ : B.Z (C.time w)= -(κ.d • F.g x)-F.g y := by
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
  have hr : (w-κ.a*C.time w)^2=κ.Q*w^2 := by rw [C.final_w,mul_pow];rfl
  have h := all_contacts H B D hg hl hq hZ (H.value hw he) hr hs
  have hv : B.Z s=C.Z H.frame w s := one_smul ℝ _
  rw [hv] at h
  exact h

#print axioms Tight.sweep
end PL01.Family
