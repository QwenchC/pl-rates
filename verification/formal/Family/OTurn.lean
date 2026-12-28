import Family.OScalar
/-! Constructing a concealed arc between orthogonal unit axes. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

open intervalIntegral
variable {ε b r q s t T : ℝ}
variable {A C : Axis E ε} {Y : E}

def velocity (A C : Axis E ε) (u : ℝ) := proj ε u • A.e+bend ε u • C.e

def advance (A C : Axis E ε) (Y : E) (T t : ℝ) :=
  Y+(ε*T) • ∫ u in t/T..1, velocity A C u

structure Frame (A C : Axis E ε) : Prop where
  fst : ‖A.e‖=1
  snd : ‖C.e‖=1
  orth : ⟪A.e,C.e⟫=0

omit [CompleteSpace E] in
lemma Frame.length (F : Frame A C) (d r : ℝ) :
    ‖d • A.e + r • C.e‖^2=d^2+r^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,F.orth,
    norm_smul,norm_smul,F.fst,F.snd,Real.norm_eq_abs,Real.norm_eq_abs,mul_one,
    mul_one,sq_abs,sq_abs]
  ring

omit [CompleteSpace E] in
lemma speed (F : Frame A C) (hc : 2*ε^2 < 1) (h : t ∈ Icc (0:ℝ) 1) :
    ‖velocity A C t‖ ≤ 1 := by
  have hi : ‖velocity A C t‖^2=1 := (F.length _ _).trans (unit hc h)
  nlinarith only [hi]

omit [CompleteSpace E] in
lemma vel_cont (A C : Axis E ε) : Continuous (velocity A C) :=
  ((proj_cont ε).smul continuous_const).add ((bend_cont ε).smul continuous_const)

omit [CompleteSpace E] in
lemma adv_top (A C : Axis E ε) (Y : E) (hT : 0 < T) :
    advance A C Y T T=Y := by simp [advance,div_self hT.ne']

lemma explicit (A C : Axis E ε) (Y : E) (T t : ℝ) :
    advance A C Y T t-Y=
    (ε*T*(∫ u in t/T..1, proj ε u)) • A.e+(ε*T*arcLen ε (t/T)) • C.e := by
  have h1 : Continuous (fun u => proj ε u • A.e) := (proj_cont ε).smul continuous_const
  have h2 : Continuous (fun u => bend ε u • C.e) := (bend_cont ε).smul continuous_const
  rw [advance,add_sub_cancel_left]
  unfold velocity arcLen
  rw [integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,smul_add,smul_smul,smul_smul]

omit [CompleteSpace E] in
lemma velocity_segment (F : Frame A C) (hc : 2*ε^2 < 1)
    (Y : E) (hs : 0 ≤ s) (hl : s < T) :
    Segment ε s T (advance A C Y T) := by
  have hT := hs.trans_lt hl
  have he := A.level.pos
  refine ⟨he,hs,hl,?_⟩
  intro t ht u hu
  have h1 : t/T ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (hs.trans ht.1) hT.le,(div_le_one hT).mpr ht.2⟩
  have h2 : u/T ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (hs.trans hu.1) hT.le,(div_le_one hT).mpr hu.2⟩
  have hh : ‖∫ v in t/T..u/T, velocity A C v‖ ≤ 1*|u/T-t/T| :=
    norm_integral_le_of_norm_le_const (fun _ h => speed F hc
      (uIcc_subset_Icc h1 h2 (uIoc_subset_uIcc h)))
  have hi := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    ((vel_cont A C).intervalIntegrable (t/T) (u/T))
    ((vel_cont A C).intervalIntegrable (u/T) 1)
  rw [advance,advance,add_sub_add_left_eq_sub,←smul_sub,←hi,add_sub_cancel_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos he hT)]
  rw [one_mul,←sub_div,abs_div,abs_of_pos hT,abs_sub_comm] at hh
  exact (mul_le_mul_of_nonneg_left hh (mul_pos he hT).le).trans (by field_simp;exact le_rfl)

lemma adv_coord (F : Frame A C) (hor : ⟪C.e,Y⟫=0) (T t : ℝ) :
    ⟪C.e,advance A C Y T t⟫=ε*T*arcLen ε (t/T) := by
  have h := congrArg (fun w => ⟪C.e,w⟫) (explicit A C Y T t)
  simp only [inner_sub_right,hor,sub_zero,inner_add_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,F.snd,show ⟪C.e,A.e⟫=0 from (real_inner_comm _ _).trans F.orth,
    mul_zero,zero_add,one_pow,mul_one] at h
  exact h

namespace Rate
variable (R : Rate ε b r)
include R

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma scale (h : 0 < T) (hb : T=b*A.G) : ε*T*arcLen ε (r*T/T)=r*A.G := by
  rw [mul_div_cancel_right₀ _ h.ne',hb]
  nth_rw 2 [R.eq]
  ring

lemma patch (F : Frame A C) (hor : ⟪C.e,Y⟫=0) (h : C.G=r*A.G) (hb : T=b*A.G) :
    Patch A C (r*T) T (advance A C Y T) := by
  have hT : 0 < T := hb.symm ▸ mul_pos R.start A.level.gt
  have h1 := mul_pos R.gt hT
  have h2 := mul_lt_of_lt_one_left hT R.lt
  have h3 : T ≤ A.G := hb.le.trans (mul_le_of_le_one_left A.level.gt.le R.end_le)
  have P := velocity_segment F R.cap Y h1.le h2
  refine ⟨P,h3,?_⟩
  intro t ht'
  let d := ε*T*(∫ u in t/T..1, proj ε u)
  let l := ε*T*arcLen ε (t/T)
  have hp := h1.le.trans ht'.1
  have htl := (div_le_one hT).mpr ht'.2
  have hd : 0 ≤ d := mul_nonneg (mul_pos R.pos hT).le (integral_nonneg htl
    (fun _ hu => ((div_nonneg hp hT.le).trans hu.1).trans (proj_ge _ hu.2)))
  have hl : 0 ≤ l := mul_nonneg (mul_pos R.pos hT).le (arc_nonneg htl)
  have hn : d^2+l^2 ≤ (ε*(T-t))^2 := by
    have hi := P.le ht' (right_mem_Icc.mpr h2.le) ht'.2
    rw [adv_top _ _ _ hT,norm_sub_rev,explicit] at hi
    rw [←F.length]
    exact pow_le_pow_left₀ (norm_nonneg _) hi 2
  have hd' : d ≤ ε*A.G :=
    (long_le R.cap hT R.pos).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ hp).trans h3) R.pos.le)
  have hl' : l ≤ C.G := by
    rw [h,←R.scale hT hb]
    exact mul_le_mul_of_nonneg_left (arc_mono ε
      (div_le_div_of_nonneg_right ht'.1 hT.le)) (mul_pos R.pos hT).le
  refine ⟨d,l,hd,hd',hl,hl',adv_coord F hor T t,?_,fund R.pos hT h3 ht'.2 hd hn le_rfl hp⟩
  rw [adv_top _ _ _ hT]
  exact explicit A C Y T t

lemma finish (F : Frame A C) (hor : ⟪C.e,Y⟫=0) (h : C.G=r*A.G) (hb : T=b*A.G) :
    ⟪C.e,advance A C Y T (r*T)⟫=C.G := by
  have hT : 0 < T := hb.symm ▸ mul_pos R.start A.level.gt
  rw [adv_coord F hor,h,R.scale hT hb]

end Rate

def dummy (E : Type*) [NormedAddCommGroup E] {ε : ℝ} (h : 0 < ε) : Axis E ε :=
  ⟨0,1,by simp,⟨h,one_pos⟩⟩

def final (A : Axis E ε) (Y : E) (T t : ℝ) := Y+(ε*(T-t)) • A.e

omit [CompleteSpace E] in
lemma final_top (A : Axis E ε) (Y : E) (T : ℝ) : final A Y T T=Y := by simp [final]

omit [CompleteSpace E] in
lemma final_patch (hc : 2*ε^2 < 1) (A : Axis E ε) (Y : E) (hT : 0 < T) (hl : T ≤ A.G) :
    Patch A (dummy E A.level.pos) 0 T (final A Y T) := by
  have he := A.level.pos
  refine ⟨⟨he,le_rfl,hT,?_⟩,hl,?_⟩
  · intro t _ s _
    rw [final,final,add_sub_add_left_eq_sub,←sub_smul,norm_smul,Real.norm_eq_abs,
      show ε*(T-t)-ε*(T-s)=ε*(s-t) by ring,abs_mul,abs_of_pos he,abs_sub_comm t s]
    exact mul_le_of_le_one_right (by positivity) A.size
  intro t ht'
  have hd := mul_nonneg he.le (sub_nonneg.mpr ht'.2)
  refine ⟨ε*(T-t),0,hd,mul_le_mul_of_nonneg_left ((sub_le_self T ht'.1).trans hl) he.le,
    le_rfl,zero_le_one,inner_zero_left _,?_,?_⟩
  · rw [final_top,final,add_sub_cancel_left,zero_smul,add_zero]
  exact fund he hT hl ht'.2 hd (by simp) (long_le hc hT he) ht'.1
