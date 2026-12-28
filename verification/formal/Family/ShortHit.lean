import Family.Scale
/-! Terminal saturation under lifting and the energy of tight steps on the short branch. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}

open WithLp

def Walk.trim (Y : Walk g κ w S ε) (h : τ ≤ S) : Walk g κ w τ ε where
  Y := Y.Y
  V := Y.V
  init := Y.init
  der t ht := (Y.der t ⟨ht.1,ht.2.trans h⟩).mono (Icc_subset_Icc le_rfl h)
  speed t ht := Y.speed t ⟨ht.1,ht.2.trans h⟩
  obs t ht := Y.obs t ⟨ht.1,ht.2.trans h⟩

namespace Barrier
variable (C : Barrier g κ w τ c b₀)
include C

lemma reach (Y : Walk g κ w S ε) (hS : τ ≤ S) {U : ℝ} (hU : 0 < U)
    (hh : ‖C.Z τ+d • g‖^2 ≤ U^2) :
    ‖Y.Y S+d • g‖^2 ≤ (U+(S-τ))^2+
      (1+(S-τ)/U)*(‖Y.Y τ+d • g‖^2-‖C.Z τ+d • g‖^2) := by
  have ht : τ ∈ Icc (0:ℝ) S := ⟨C.time.le,hS⟩
  apply extend_scalar (u:=‖Y.Y τ+d • g‖) (norm_nonneg _) hU (sub_nonneg.mpr hS)
  · calc
      _ = ‖(Y.Y τ+d • g)+(Y.Y S-Y.Y τ)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans
        (add_le_add le_rfl (Y.dist ht (right_mem_Icc.mpr (C.time.le.trans hS)) hS))
  · linarith only [hh]

end Barrier

variable [CompleteSpace E] {F : Smooth E} {x y : E}

theorem saturate_lifted {g : WithLp 2 (E × ℝ)} {U : ℝ}
    (C : Barrier g κ w τ c b₀) (D : C.EndData d)
    (hg : g = embed (F.g x)) (hS : τ ≤ S) (hs : κ.a*S < w)
    (hU : 0 < U) (hh : ‖C.Z τ+d • g‖^2 ≤ U^2)
    (hr : w-κ.a*S = r*w) (hfin : U+(S-τ) ≤ r*‖g‖)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F κ.p) (hf : Strong F κ.lower)
    (hy : y=step F (1+d) x) (hit : F.f y=r^2*F.f x) :
    C.Saturated d ∧ ‖F.g y‖^2=r^2*‖F.g x‖^2 := by
  subst g
  rw [embed_norm] at hfin
  have ha := C.pos
  have hS' := C.time.trans_le hS
  have hb := pow_le_pow_left₀ (add_nonneg hU.le (sub_nonneg.mpr hS)) hfin 2
  have hk : (w-κ.a*S)^2/κ.a + (r*‖F.g x‖)^2 = 2*F.f y := by
    rw [hr,hit]
    field_simp
    linear_combination -(r^2) * hval
  let K := |errorAt F x y S|
  have ht (ε : ℝ) (he : 0 < ε) (he' : ε < 1/2) :
      ∃ Y : Walk (F.g x) κ w S ε, ‖F.g y+(Y.Y S+d • F.g x)‖^2/2 ≤
        ‖Y.Y S+d • F.g x‖^2-(r*‖F.g x‖)^2+ε*K := by
    obtain ⟨η,hη,hη',⟨Y⟩⟩ := full_path hf hS' hs hval pl he he'
    have h := Y.at_point hS' hη hη' he' y
    rw [errorVec,delta,show y-center F x (Y.Y S)= -(Y.Y S+d • F.g x) by
      rw [hy,center,step];module,norm_neg,sub_neg_eq_add] at h
    refine ⟨Y.toWalk,?_⟩
    unfold K
    linarith only [h,hk]
  let M := 1+(S-τ)/U
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sub_nonneg.mpr hS) hU.le)
  constructor
  · refine ⟨K/M,?_⟩
    intro ε he he'
    obtain ⟨Y,hY⟩ := ht ε he he'
    refine ⟨Y.up.trim hS,?_⟩
    have h := C.reach Y.up hS hU hh
    change ‖embed (Y.Y S)+d • embed (F.g x)‖^2 ≤ _ at h
    rw [← map_smul,← map_add,embed_norm] at h
    change _ ≤ ‖Y.up.Y τ+d • embed (F.g x)‖^2+ε*(K/M)
    rw [← map_smul,← sub_le_iff_le_add',← mul_div_assoc,le_div_iff₀ hM]
    unfold M
    linarith only [hb,hY,h,sq_nonneg ‖F.g y+(Y.Y S+d • F.g x)‖]
  let J := (1+(S-τ)/U)*D.err
  let A (v : E) := |‖v‖^2-(r*‖F.g x‖)^2|
  have hA : A (F.g y) ≤ 0 := by
    apply near_point (K:=2*(J+K)) (L:=|J|+|K|) (by unfold A;fun_prop)
    intro ε he he'
    obtain ⟨Y,hY⟩ := ht ε he he'
    have h := C.extend D (Y:=Y.up) hS he hU hh
    change ‖embed (Y.Y S)+d • embed (F.g x)‖^2 ≤ _ at h
    rw [← map_smul,← map_add,embed_norm] at h
    have h0 : ‖Y.Y S+d • F.g x‖^2 ≤ (r*‖F.g x‖)^2+ε*J :=
      h.trans (add_le_add hb le_rfl)
    refine ⟨-(Y.Y S+d • F.g x),?_,?_⟩
    · rw [show -(Y.Y S+d • F.g x)-F.g y= -(F.g y+(Y.Y S+d • F.g x)) by abel,norm_neg]
      linarith only [h0,hY]
    unfold A
    rw [norm_neg,abs_le]
    constructor <;> linarith only [h0,hY,sq_nonneg ‖F.g y+(Y.Y S+d • F.g x)‖,
      mul_le_mul_of_nonneg_left (le_abs_self J) he.le,mul_le_mul_of_nonneg_left (le_abs_self K) he.le,
      mul_nonneg he.le (abs_nonneg K),mul_nonneg he.le (abs_nonneg J)]
  unfold A at hA
  rw [abs_nonpos_iff,sub_eq_zero,mul_pow] at hA
  exact hA

def shortArc (κ : Param) {v : ℝ} (hv : 0 < v) (hl : v ≤ root κ 0) :
    Pattern κ (lowD κ v) (lowR κ v) := by
  have ha := κ.ha
  have hh := lowD_mono κ |>.monotoneOn ⟨hv.le,hl⟩ (right_mem_Icc.mpr (hv.le.trans hl)) hl
  rw [lowD_end κ] at hh
  have hb := lowP_range κ hv hl
  let δ := (ratio κ 0 v-lowP κ v)/(1+κ.a)
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hb.2) (by positivity)
  refine ⟨ha,(lowD_pos κ hv hl).le,hh.trans (critical_lt_one κ le_rfl).le,0,v,
    ratio κ 0 v,lowP κ v,δ,le_rfl,hv,ratio_pos κ _ _,ratio_lt κ le_rfl hv,
    ratio_circle κ _ _,(alpha_range κ hv hl).2,hb.1,hd,?_,?_,zero_mul _,?_,?_,?_,?_⟩
  · unfold lowR δ
    field_simp
    ring
  · unfold lowR δ
    field_simp
    ring
  · rw [lowK_start κ hv,Mzero,lowP_mul κ hv]
    ring
  · rw [lowK_start κ hv,Mzero,lowK_eq κ hv]
    have hs := low_sin κ hv hl
    field_simp
    ring
  · intro hm
    rw [lowD_convex hm hv,lowP_convex hm hv,ratio_convex hm,Mzero,cos_arctan,zero_mul,
      zero_mul,add_zero,J]
    change -(1-(1/M v)^2)/(2*κ.a*1)+_ = -(M v*_/ (2*κ.a*v))*(1/M v)
    have := Mpos v
    rw [← Msq]
    field_simp
    ring
  · intro hm
    rw [lowP_convex hm hv,Mzero,sin_arctan,zero_mul,zero_mul,add_zero,show J 0=0 by simp [J],sub_zero]
    change 1*J v/(2*κ.a) = M v*J v/(2*κ.a*v)*(v/M v)
    have := Mpos v
    field_simp


lemma short_exists (κ : Param) (hd : 0 < d) (hd' : d ≤ critical κ 0) :
    ∃ C : Pattern κ d (factor κ (1+d)), C.z=0 := by
  obtain ⟨hv,he⟩ := lowSolve_spec κ hd hd'
  rw [factor_low κ hd hd']
  generalize lowSolve κ d = v at hv he ⊢
  rw [← he]
  exact ⟨shortArc κ hv.1 hv.2,rfl⟩

lemma excess_pos {F : Smooth E} (x : E) (hx : 0 < F.f x) (hd : 0 < d)
    (hd' : d < r) (hr : r < 1) (hy : F.f (step F (1+d) x) = r^2*F.f x) :
    ‖F.g x‖^2 < 2*F.f x := by
  have h1 := sub_pos.mpr ((sq_lt_sq₀ hd.le (hd.trans hd').le).mpr hd')
  have h := upper_quad F x (step F (1+d) x)
  rw [show step F (1+d) x-(x-F.g x)= -(d • F.g x) by unfold step;module,norm_neg,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hy] at h
  have h2 : d^2 < 1 := by nlinarith [hd,hd'.trans hr]
  by_contra! hn
  linarith only [h,mul_pos h1 hx,mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr h2.le)]

lemma short_hit (pl : PL F κ.p) (hf : Strong F κ.lower) (hx : 0 < F.f x)
    (hd : 0 < d) (hd' : d ≤ critical κ 0)
    (hy : y=step F (1+d) x) (hit : F.f y=(factor κ (1+d))^2*F.f x) :
    ‖F.g x‖^2=2*κ.p*F.f x ∧ ‖F.g y‖^2=2*κ.p*F.f y := by
  obtain ⟨C,hz⟩ := short_exists κ hd hd'
  have ha := κ.ha
  have h1 := (le_max_right _ _).trans_lt (middle_gap κ (by linarith only [hd] : 1 < 1+d)
    (by linarith only [hd',critical_lt κ (le_refl (0:ℝ))]))
  rw [add_sub_cancel_left] at h1
  have hex := excess_pos x hx hd h1 C.rlt (hy ▸ hit)
  let w := Real.sqrt (2*κ.a*F.f x-κ.a*‖F.g x‖^2)
  have hp : 0 < 2*κ.a*F.f x-κ.a*‖F.g x‖^2 := by linarith only [mul_lt_mul_of_pos_left hex ha]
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
  have hj : c • C.g D w = embed (F.g x) := by
    change c • (M C.z*w) • ‖F.g x‖⁻¹ • toLp 2 (F.g x,(0:ℝ)) = toLp 2 (F.g x,(0:ℝ))
    rw [smul_smul,show c*(M C.z*w) = ‖F.g x‖ from
      div_mul_cancel₀ _ (mul_pos (Mpos _) hw).ne',smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
  have hm' : w ≤ ‖c • C.g D w‖ := by rw [hj,embed_norm];exact hm
  obtain ⟨U,hU,hb,hb'⟩ := C.finish D hw hc hm'
  have hh := saturate_lifted (C.barrier D hw hc) (C.terminal D hw hc) hj (C.time_le hw)
    (C.length_stop hw) hU hb (C.final_r w) hb' hv pl hf hy hit
  have hc' := C.saturated_scale D hw hc hz hh.1
  unfold c at hc'
  rw [hz,Mzero,one_mul,div_le_iff₀ hw,one_mul] at hc'
  rw [le_antisymm hm hc'] at hv
  have h0 : ‖F.g x‖^2=2*κ.p*F.f x := by
    rw [Param.p]
    field_simp
    linarith only [hv]
  refine ⟨h0,?_⟩
  rw [hh.2,h0,hit]
  ring

#print axioms short_hit
end PL01.Family
