import PL01.Repeat
/-! The unique positive turning parameter v(z). No implicit choices of branches. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01

def F (a z v : ℝ) := angle a z v-arctan (2*v+z)
def Fv (a z v : ℝ) := b a/(b a+v^2)-2/(1+(2*v+z)^2)
def Fz (a z v : ℝ) := 1/(1+z^2)-b a/(b a+z^2)-1/(1+(2*v+z)^2)
def cut (a : ℝ) := √(b a/(4*b a-2))

variable {a z v : ℝ}
lemma atan_K_der (ha : 0 < a) (v : ℝ) :
    HasDerivAt (fun x => K a*arctan (x/K a)) (b a/(b a+v^2)) v := by
  have hk := Kpos ha
  convert (((hasDerivAt_id' v).div_const (K a)).arctan.const_mul (K a)) using 1 <;> try rfl
  rw [← Ksq ha]
  field_simp

lemma F_v (ha : 0 < a) (z v : ℝ) : HasDerivAt (F a z) (Fv a z v) v := by
  convert (angle_der ha z v).sub ((((hasDerivAt_id' v).const_mul 2).add_const z).arctan) using 1 <;> try rfl
  unfold Fv
  ring
lemma F_z (ha : 0 < a) (z v : ℝ) :
    HasDerivAt (fun y => F a y v) (Fz a z v) z := by
  have h := ((Real.hasDerivAt_arctan z).add ((atan_K_der ha z).const_sub
    (K a*arctan (v/K a)))).sub (((hasDerivAt_id' z).const_add (2*v)).arctan)
  convert h using 1 <;> try rfl
  · ext y
    simp only [F,angle,Pi.sub_apply,Pi.add_apply]
    ring
  · unfold Fz
    ring

lemma Fz_neg (ha : 0 < a) (z v : ℝ) : Fz a z v < 0 := by
  have hb := bpos ha
  have h : 1/(1+z^2) ≤ b a/(b a+z^2) := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (b_gt ha).le (sq_nonneg z)]
  exact sub_neg.mpr (lt_of_le_of_lt (sub_nonpos.mpr h) (by positivity))

lemma F_anti (ha : 0 < a) (v : ℝ) : StrictAnti (fun z => F a z v) := by
  apply strictAnti_of_deriv_neg
  intro z
  rw [(F_z ha z v).deriv]
  exact Fz_neg ha z v

lemma F_cont (a z : ℝ) : Continuous (F a z) := by unfold F angle;fun_prop
lemma F_cont_z (a v : ℝ) : Continuous (fun z => F a z v) := by unfold F angle;fun_prop
lemma cut_pos (ha : 0 < a) : 0 < cut a :=
  sqrt_pos.mpr (div_pos (bpos ha) (by linarith [b_gt ha]))
lemma cut_sq (ha : 0 < a) : (4*b a-2)*cut a^2 = b a := by
  rw [cut,sq_sqrt (sqrt_pos.mp (cut_pos ha)).le,mul_div_cancel₀ _ (by linarith [b_gt ha])]
lemma Fv_pos (ha : 0 < a) (hz : 0 ≤ z) (hv : cut a < v) : 0 < Fv a z v := by
  have hb := bpos ha
  have hc := cut_pos ha
  have h : cut a^2 < v^2 := (sq_lt_sq₀ hc.le (hc.trans hv).le).mpr hv
  have hk : 0 < 4*b a-2 := by linarith [b_gt ha]
  unfold Fv
  rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h hk,cut_sq ha,
    mul_nonneg (mul_nonneg hb.le (hc.trans hv).le) hz,mul_nonneg hb.le (sq_nonneg z)]

lemma F_mono (ha : 0 < a) (hz : 0 ≤ z) : StrictMonoOn (F a z) (Ici (cut a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (F_cont _ _).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(F_v ha z x).deriv]
  exact Fv_pos ha hz hx

lemma F_start (ha : 0 < a) (hz : 0 ≤ z) (hv : 0 < v) (hv' : v ≤ cut a) : F a z v < 0 := by
  have h : StrictAntiOn (F a 0) (Icc 0 (cut a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (F_cont _ _).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(F_v ha _ _).deriv,Fv,sub_neg]
    have hb := bpos ha
    have h1 := (sq_lt_sq₀ hx.1.le (cut_pos ha).le).mpr hx.2
    have h2 : 0 < 4*b a-2 := by linarith [b_gt ha]
    field_simp
    linarith only [mul_lt_mul_of_pos_left h1 h2,cut_sq ha]
  have ht := h (left_mem_Icc.mpr (cut_pos ha).le) ⟨hv.le,hv'⟩ hv
  rw [show F a 0 0=0 by simp [F]] at ht
  exact ((F_anti ha v).antitone hz).trans_lt ht

lemma F_infty (ha : 0 < a) (hz : 0 ≤ z) : ∀ᶠ v in atTop, 0 < F a z v := by
  have hk := Kpos ha
  have hp := Kgt ha
  have h1 : Tendsto (fun v : ℝ => v/K a) atTop atTop :=
    tendsto_id.atTop_div_const hk
  have h2 : Tendsto (fun v : ℝ => 2*v+z) atTop atTop :=
    tendsto_atTop_mono (fun v => le_add_of_nonneg_right hz)
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have h3 := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  have h4 := ((((h3.comp h1).sub_const (arctan (z/K a))).const_mul (K a)).const_add
    (arctan z)).sub (h3.comp h2)
  have hx := arctan_strictMono.monotone (div_le_self hz hp.le)
  have hy := mul_lt_mul_of_pos_right hp (sub_pos.mpr (arctan_lt_pi_div_two (z/K a)))
  exact h4.eventually_const_lt (by linarith only [hx,hy] :
    0 < arctan z+K a*(π/2-arctan (z/K a))-π/2)

theorem root_exists (ha : 0 < a) (hz : 0 ≤ z) :
    ∃ v, cut a < v ∧ F a z v = 0 := by
  obtain ⟨u,hu,hp⟩ := ((eventually_ge_atTop (cut a)).and (F_infty ha hz)).exists
  have hn := F_start ha hz (cut_pos ha) le_rfl
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hu (F_cont a z).continuousOn
    (show (0:ℝ) ∈ Icc (F a z (cut a)) (F a z u) from ⟨hn.le,hp.le⟩)
  exact ⟨x,lt_of_le_of_ne hx.1 (by intro he;rw [he,h] at hn;exact lt_irrefl _ hn),h⟩

def root (a z : ℝ) : ℝ := if h : 0 < a ∧ 0 ≤ z
  then (root_exists h.1 h.2).choose else 0

lemma root_spec (ha : 0 < a) (hz : 0 ≤ z) :
    cut a < root a z ∧ F a z (root a z) = 0 := by
  rw [root,dite_eq_left ⟨ha,hz⟩]
  exact (root_exists ha hz).choose_spec
lemma root_pos (ha : 0 < a) (hz : 0 ≤ z) : 0 < root a z := (cut_pos ha).trans (root_spec ha hz).1
lemma root_eq (ha : 0 < a) (hz : 0 ≤ z) : F a z (root a z) = 0 := (root_spec ha hz).2

lemma F_left (ha : 0 < a) (hz : 0 ≤ z) (hv : 0 < v) (h : v < root a z) :
    F a z v < 0 := by
  rcases le_or_gt v (cut a) with hl|hl
  · exact F_start ha hz hv hl
  exact ((F_mono ha hz) hl.le (root_spec ha hz).1.le h).trans_eq (root_eq ha hz)
lemma F_right (ha : 0 < a) (hz : 0 ≤ z) (h : root a z < v) : 0 < F a z v := by
  have hc := (root_spec ha hz).1
  exact (root_eq ha hz).symm.trans_lt ((F_mono ha hz) hc.le (hc.trans h).le h)

lemma root_lt_of_F (ha : 0 < a) (hz : 0 ≤ z) (hv : 0 < v) (h : 0 < F a z v) :
    root a z < v := by
  by_contra! hl
  rcases hl.eq_or_lt with he|he
  · rw [he,root_eq ha hz] at h
    exact lt_irrefl _ h
  · exact not_lt.mpr h.le (F_left ha hz hv he)

lemma lt_root_of_F (ha : 0 < a) (hz : 0 ≤ z) (h : F a z v < 0) :
    v < root a z := by
  by_contra! hl
  rcases hl.eq_or_lt with he|he
  · rw [← he,root_eq ha hz] at h
    exact lt_irrefl _ h
  · exact not_lt.mpr h.le (F_right ha hz he)

lemma root_gt (ha : 0 < a) (hz : 0 ≤ z) : z < root a z := by
  rcases hz.eq_or_lt with he|he
  · rw [← he];exact root_pos ha le_rfl
  · apply lt_root_of_F ha hz
    rw [F,angle_start,sub_neg]
    exact arctan_strictMono (by linarith)

theorem root_unique (ha : 0 < a) (hz : 0 ≤ z) (hv : z < v) (h : F a z v = 0) :
    v = root a z := by
  rcases lt_trichotomy v (root a z) with hl|hl|hl
  · exact False.elim (ne_of_lt (F_left ha hz (hz.trans_lt hv) hl) h)
  · exact hl
  · exact False.elim ((ne_of_gt (F_right ha hz hl)) h)

theorem root_increasing (ha : 0 < a) : StrictMonoOn (root a) (Ici 0) := by
  intro z hz y hy h
  apply lt_root_of_F ha hy
  exact ((F_anti ha (root a z)) h).trans_eq (root_eq ha hz)

theorem root_cont (ha : 0 < a) : ContinuousOn (root a) (Ici 0) := by
  intro z hz
  apply tendsto_order.mpr
  constructor
  · intro v hv
    rcases le_or_gt v 0 with h|h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact h.trans_lt (root_pos ha hy)
    · have ht : ∀ᶠ y in 𝓝 z, F a y v < 0 :=
        (F_cont_z a v).continuousAt.eventually_lt continuousAt_const (F_left ha hz h hv)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht] with y hy he
      exact lt_root_of_F ha hy he
  · intro v hv
    have ht : ∀ᶠ y in 𝓝 z, 0 < F a y v :=
      continuousAt_const.eventually_lt (F_cont_z a v).continuousAt (F_right ha hz hv)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht] with y hy he
    exact root_lt_of_F ha hy ((root_pos ha hz).trans hv) he

#print axioms root_cont

lemma dslope_limit {f : ℝ → ℝ} {x g : ℝ} (hg : HasDerivAt f g x) :
    Tendsto (dslope f x) (𝓝 x) (𝓝 g) := by
  have h := (continuousAt_dslope_same.mpr hg.differentiableAt).tendsto
  rwa [dslope_same,hg.deriv] at h

lemma implicit_derivative {f g h v : ℝ → ℝ} {s x y z : ℝ}
    (hf : HasDerivAt f x s) (hg : HasDerivAt g y (v s))
    (hh : HasDerivAt h z (2*v s+s)) (hv : ContinuousAt v s)
    (he : ∀ᶠ t in 𝓝 s, f t+g (v t)=h (2*v t+t)) (hpos : 0 < y-2*z) :
    HasDerivAt v (-(x-z)/(y-2*z)) s := by
  let X := dslope f s
  let Y t := dslope g (v s) (v t)
  let Z t := dslope h (2*v s+s) (2*v t+t)
  have hx : Tendsto X (𝓝 s) (𝓝 x) := dslope_limit hf
  have hy : Tendsto Y (𝓝 s) (𝓝 y) := (dslope_limit hg).comp hv
  have hz : Tendsto Z (𝓝 s) (𝓝 z) :=
    (dslope_limit hh).comp ((hv.const_mul (2:ℝ)).add (continuousAt_id' s))
  have hd := hy.sub (hz.const_mul 2)
  have hl := ((hx.sub hz).neg.div hd hpos.ne')
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (tendsto_nhdsWithin_of_tendsto_nhds hl).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,
    mem_nhdsWithin_of_mem_nhds (hd.eventually_const_lt hpos)] with t ht he' hp
  have hts : t-s ≠ 0 := sub_ne_zero.mpr (by simpa using ht)
  have h1 : (t-s)*X t = f t-f s := sub_smul_dslope f s t
  have h2 : (v t-v s)*Y t = g (v t)-g (v s) := sub_smul_dslope g (v s) (v t)
  have h3 : (2*v t+t-(2*v s+s))*Z t = h (2*v t+t)-h (2*v s+s) := sub_smul_dslope h (2*v s+s) (2*v t+t)
  change 0 < Y t-2*Z t at hp
  change -(X t-Z t)/(Y t-2*Z t) = _
  rw [slope_def_field,div_eq_div_iff hp.ne' hts]
  linarith only [h1,h2,h3,he',he.self_of_nhds]

lemma root_der (ha : 0 < a) (hz : 0 < z) :
    HasDerivAt (root a) (-Fz a z (root a z)/Fv a z (root a z)) z := by
  have hf := (Real.hasDerivAt_arctan z).sub (atan_K_der ha z)
  have hg := atan_K_der ha (root a z)
  have hh := Real.hasDerivAt_arctan (2*root a z+z)
  have hp := Fv_pos ha hz.le (root_spec ha hz.le).1
  unfold Fv at hp
  rw [show 2/(1+(2*root a z+z)^2)=2*(1/(1+(2*root a z+z)^2)) by ring] at hp
  have hc := (root_cont ha).continuousAt (Ici_mem_nhds hz)
  unfold Fv Fz
  rw [show 2/(1+(2*root a z+z)^2)=2*(1/(1+(2*root a z+z)^2)) by ring]
  apply implicit_derivative hf hg hh hc _ hp
  filter_upwards [Ici_mem_nhds hz] with t ht
  have h := root_eq ha ht
  simp only [F,angle] at h
  simp only [Pi.sub_apply]
  linarith only [h]
#print axioms root_der
end PL01
