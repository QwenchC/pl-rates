import Family.IPTwo
/-! The switching level is the distance from zero to the gradient segment. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace PairTest
open intervalIntegral

variable {g w : E} {b q : ℝ} {v : ℝ → ℝ} {U : ℝ → E}

def chord (g w : E) (k : ℝ) := (1-k) • w + k • g
def gap (g w : E) := sInf ((fun k => ‖chord g w k‖) '' Icc (0:ℝ) 1)

omit [CompleteSpace E] in
lemma gap_le {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) (g w : E) : gap g w ≤ ‖chord g w k‖ := by
  refine csInf_le ⟨0,?_⟩ (mem_image_of_mem _ hk)
  rintro _ ⟨k,_,rfl⟩
  exact norm_nonneg _

omit [CompleteSpace E] in
lemma gap_ge {z : E} (hz : ‖z‖ ≤ 1) (hg : q ≤ ⟪g,z⟫) (hw : q ≤ ⟪w,z⟫) :
    q ≤ gap g w := by
  apply le_csInf ((nonempty_Icc.mpr zero_le_one).image _)
  rintro _ ⟨k,hk,rfl⟩
  have hh := (real_inner_le_norm (chord g w k) z).trans
    (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
  rw [chord,inner_add_left,real_inner_smul_left,real_inner_smul_left,mul_one] at hh
  unfold chord
  linarith only [hh, mul_le_mul_of_nonneg_left hg hk.1,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hk.2)]

omit [CompleteSpace E] in
lemma arc_gap (h : Arc g w b v U) (hb : 0 < b) (H : Turn v b q) :
    q = min 1 (gap g w/b) := by
  have hh : b*q ≤ v q := by
    rcases H.left with eq|hl
    · rw [eq,mul_zero]
      obtain ⟨l,_,he⟩ := h.price 0 (left_mem_Ico.mpr zero_lt_one)
      rw [mul_zero,mul_zero,add_zero] at he
      exact he ▸ norm_nonneg _
    exact hl
  have he : q ≤ gap g w/b := by
    rw [le_div_iff₀ hb,mul_comm]
    exact gap_ge (h.norm q H.cell) (h.stay q H.cell) ((h.eval q).symm ▸ hh)
  rcases H.cell.2.eq_or_lt with e|lt
  · rw [min_eq_left (e ▸ he),e]
  have hv := H.right.resolve_left (ne_of_lt lt)
  obtain ⟨l,hl,hq⟩ := h.price q ⟨H.cell.1,lt⟩
  have hp : 0 < 1+l := by positivity
  have h0 : l/(1+l) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hl hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩
  have hc := gap_le h0 g w
  have e : chord g w (l/(1+l))=(1+l)⁻¹ • (w+l • g) := by
    rw [chord,smul_add,smul_smul,show 1-l/(1+l)=(1+l)⁻¹ by field_simp;ring,div_eq_inv_mul]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hq,←div_eq_inv_mul] at hc
  rw [le_div_iff₀ hp] at hc
  refine le_antisymm (le_min lt.le he) (min_le_of_right_le ((div_le_iff₀ hb).mpr ?_))
  apply le_of_mul_le_mul_right _ hp
  linarith only [hc,hv]

def bar (g w : E) := max 0 (min 1 (⟪w,w-g⟫/‖w-g‖^2))

omit [CompleteSpace E] in
lemma clipped (g w : E) : bar g w ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma tangent_clip {u y : ℝ} (hu : 0 < u) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    let k := max 0 (min 1 (y/u))
    0 ≤ (k*u-y)*(s-k) := by
  dsimp only
  rcases le_or_gt (y/u) 0 with hl|hl
  · rw [max_eq_left ((min_le_right _ _).trans hl),zero_mul,sub_zero]
    exact mul_nonneg (sub_nonneg.mpr (by simpa using (div_le_iff₀ hu).mp hl)) hs.1
  rcases le_or_gt (y/u) 1 with hh|hh
  · rw [min_eq_right hh,max_eq_right hl.le,div_mul_cancel₀ _ hu.ne',sub_self,zero_mul]
  rw [min_eq_left hh.le,max_eq_right zero_le_one]
  exact mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr ((le_div_iff₀ hu).mp hh.le)) (sub_nonpos.mpr hs.2)

omit [CompleteSpace E] in
theorem closest (g w : E) : gap g w=‖chord g w (bar g w)‖ := by
  refine le_antisymm (gap_le (clipped _ _) _ _)
    (le_csInf ((nonempty_Icc.mpr zero_le_one).image _) ?_)
  rintro _ ⟨s,hs,rfl⟩
  have he (r : ℝ) : chord g w r=w-r • (w-g) := by unfold chord;module
  dsimp only
  rw [he,he]
  by_cases h : w=g
  · rw [h,sub_self,smul_zero,smul_zero]
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have ht := tangent_clip (y:=⟪w,w-g⟫) hp hs
  change 0 ≤ (bar g w * ‖w-g‖^2-⟪w,w-g⟫)*(s-bar g w) at ht
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,norm_sub_sq_real w,real_inner_smul_right,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [ht,mul_nonneg (sq_nonneg (s-bar g w)) hp.le]

def scalar (a : ℝ) (x y : Site E) : Prop :=
  let R := x.radius a
  let b := a*R
  let v := profile x.g y.g b
  let q := min 1 (‖chord x.g y.g (bar x.g y.g)‖/b)
  0 ≤ x.rest ∧ b ≤ ‖x.g‖ ∧ y.test 0 x.y ≤ budget v b R q

omit [CompleteSpace E] in
lemma scalar_iff {a : ℝ} (ha : 0 < a) (x y : Site E) : test a x y ↔ scalar a x y := by
  dsimp only [test,scalar]
  rw [←closest]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hg
  have h := turn_exists (a*x.radius a) (profile_cont x.g y.g (a*x.radius a))
  rcases (Site.radius_nn x a).eq_or_lt with e|p
  · obtain ⟨q,hq⟩ := h
    rw [←e,mul_zero] at hq ⊢
    simp only [budget,mul_zero,zero_div,zero_mul,add_zero,div_zero]
    exact ⟨fun ⟨_,_,hz⟩ => hz,fun hz => ⟨q,hq,hz⟩⟩
  have hb := mul_pos ha p
  obtain ⟨U,hU⟩ := velocity hb hg y.g
  constructor
  · rintro ⟨q,hq,hb'⟩
    rwa [arc_gap hU hb hq] at hb'
  obtain ⟨q,hq⟩ := h
  rw [←arc_gap hU hb hq]
  exact fun hh => ⟨q,hq,hh⟩

theorem criterion {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x y : Site E) :
    (∃ F : Smooth E, Realizes F p 0 {x,y}) ↔
    scalar (p/(1-p)) x y ∧ scalar (p/(1-p)) y x := by
  have ha := div_pos hp (sub_pos.mpr hp')
  rw [normalized hp hp',scalar_iff ha,scalar_iff ha]
