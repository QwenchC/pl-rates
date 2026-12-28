import Family.OBundle
/-! Lipschitz arcs and the minimum support slope at positive times. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

variable {ε s t T : ℝ} {x y Y : E} {S : Set (E × ℝ)} {Z : ℝ → E}
omit [CompleteSpace E]

structure Segment (ε s T : ℝ) (Z : ℝ → E) : Prop where
  pos : 0 < ε
  nn : 0 ≤ s
  len : s < T
  lip : ∀ t ∈ Icc s T, ∀ r ∈ Icc s T, ‖Z t-Z r‖ ≤ ε*|t-r|

def graphArc (ε s T : ℝ) (Z : ℝ → E) : Set (E × ℝ) :=
  (fun t => (Z t,ht ε t)) '' Icc s T

lemma ht_mono (he : 0 < ε) (hs : 0 ≤ s) : ht ε s ≤ ht ε t ↔ s ≤ |t| := by
  unfold ht
  rw [div_le_div_iff_of_pos_right (by norm_num),mul_le_mul_iff_right₀ he,←sq_abs t]
  exact sq_le_sq₀ hs (abs_nonneg t)

namespace Segment
variable (P : Segment ε s T Z)
include P
section
omit [InnerProductSpace ℝ E]

lemma start : (Z T,ht ε T) ∈ graphArc ε s T Z :=
  mem_image_of_mem _ (right_mem_Icc.mpr P.len.le)

lemma stop : (Z s,ht ε s) ∈ graphArc ε s T Z :=
  mem_image_of_mem _ (left_mem_Icc.mpr P.len.le)

lemma le {l : ℝ} (hl : l ∈ Icc s T) (ht : t ∈ Icc s T) (h : l ≤ t) :
    ‖Z t-Z l‖ ≤ ε*(t-l) := by
  simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using P.lip t ht l hl

lemma compact : IsCompact (graphArc ε s T Z) := by
  have hh : LipschitzOnWith ⟨ε,P.pos.le⟩ Z (Icc s T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht r hr
    rw [dist_eq_norm,Real.dist_eq]
    exact P.lip t ht r hr
  exact isCompact_Icc.image_of_continuousOn
    (hh.continuousOn.prodMk (show Continuous (ht ε) by unfold ht;fun_prop).continuousOn)

lemma chord (ht' : t ∈ Icc s T) {l : ℝ} (hl : l ∈ Icc s T) (h : ht ε l ≤ ht ε t) :
    t*‖Z t-Z l‖ ≤ 2*(ht ε t-ht ε l) := by
  have hl0 := P.nn.trans hl.1
  have ht0 := P.nn.trans ht'.1
  have hlt := (ht_mono P.pos hl0).mp h
  rw [abs_of_nonneg ht0] at hlt
  refine (mul_le_mul_of_nonneg_left (P.le hl ht' hlt) ht0).trans ?_
  unfold ht
  nlinarith only [mul_nonneg (mul_nonneg P.pos.le hl0) (sub_nonneg.mpr hlt)]

end
lemma velocity (ht' : t ∈ Icc s T) (hts : s < t) {v : E}
    (h : Touch (graphArc ε s T Z) (Z t,ht ε t) v) : t ≤ ‖v‖ := by
  by_contra! hn
  let l := max s ‖v‖
  have hl : l < t := max_lt hts hn
  have hu : l ∈ Icc s T := ⟨le_max_left _ _,hl.le.trans ht'.2⟩
  have hb := touch_iff.mp h _ (show (Z l,ht ε l) ∈ graphArc ε s T Z from mem_image_of_mem _ hu)
  simp only [inner_sub_right,ht] at hb
  have hd := (real_inner_le_norm v (Z t-Z l)).trans
    (mul_le_mul_of_nonneg_left (P.le hu ht' hl.le) (norm_nonneg _))
  rw [inner_sub_right] at hd
  have he : 0 < ε*(t-l)*(t+l-2*‖v‖) :=
    mul_pos (mul_pos P.pos (by linarith only [hl])) (by linarith only [hl,show ‖v‖ ≤ l from le_max_right _ _])
  linarith only [hb,hd,he]

lemma growth (B : Bundle ε T (Z T) S) :
    ∀ u ∈ S ∪ graphArc ε s T Z, wall ε s (Z s) u.1 ≤ u.2 := by
  have hs : s ∈ Icc s T := left_mem_Icc.mpr P.len.le
  rintro u (h|⟨l,hl,rfl⟩)
  · exact (wall_trans P.pos P.nn (P.le hs (right_mem_Icc.mpr P.len.le) P.len.le) _).trans
      (B.growth _ h)
  exact (wall_trans P.pos P.nn (P.le hs hl hl.1) _).trans (wall_at _ _ _).le

end Segment

namespace Axis
variable (A : Axis E ε) {F : Set (E × ℝ)} {u : E × ℝ} {v : E} {M : ℝ}

lemma upper (h : ∀ w ∈ F, (A.up w).2 ≤ M) (hu : A.down u ∈ convexHull ℝ F) :
    u.2 ≤ M := by
  rw [←A.up_down u]
  apply hull_ind (P:=fun w => (A.up w).2 ≤ M) h _ hu
  intro w hw z hz a b ha hb he
  simp only [up,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul] at hw hz ⊢
  linarith only [A.jensen w.1 z.1 ha hb he,mul_le_mul_of_nonneg_left hw ha,
    mul_le_mul_of_nonneg_left hz hb,congrArg (fun t => t*M) he]

lemma radial (hT : 0 ≤ T) (h : ∀ w ∈ F, T*‖Y-w.1‖ ≤ 2*(M-(A.up w).2))
    (hu : A.down u ∈ convexHull ℝ F) : T*‖Y-u.1‖ ≤ 2*(M-u.2) := by
  rw [←A.up_down u]
  apply hull_ind (P:=fun w => T*‖Y-w.1‖ ≤ 2*(M-(A.up w).2)) h _ hu
  intro w hw z hz a b ha hb he
  simp only [up,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,smul_eq_mul] at hw hz ⊢
  have hv : Y-(a • w.1 + b • z.1) = a • (Y-w.1)+b • (Y-z.1) := by
    rw [smul_sub,smul_sub,show a • Y-a • w.1+(b • Y-b • z.1)=a • Y+b • Y-(a • w.1+b • z.1) by abel,
      ←add_smul,he,one_smul]
  have hn := norm_add_le (a • (Y-w.1)) (b • (Y-z.1))
  rw [←hv,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg hb] at hn
  linarith only [A.jensen w.1 z.1 ha hb he,mul_le_mul_of_nonneg_left hw ha,
    mul_le_mul_of_nonneg_left hz hb,congrArg (fun t => t*M) he,mul_le_mul_of_nonneg_left hn hT]

lemma restore (h : Touch (A.core S) (A.down u) v) :
    Touch S u (v+A.grad u.1) := by
  rw [touch_iff]
  intro w hw
  have hi := touch_iff.mp h (A.down w) (subset_convexHull ℝ _ (mem_image_of_mem _ hw))
  simp only [down] at hi
  rw [inner_add_left]
  linarith only [hi,A.supporting u.1 w.1]

lemma carry (hT : 0 ≤ T) (h : T*‖Y-u.1‖ ≤ 2*(ht ε T-u.2))
    (hv : T ≤ ‖v-A.grad u.1+A.grad Y‖) :
    2*u.2 ≤ ε*‖v‖^2 := by
  have he := A.level.pos
  rw [sub_add_eq_add_sub,add_sub_assoc] at hv
  have hn := hv.trans ((norm_add_le _ _).trans (add_le_add_right (A.lip Y u.1) _))
  rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)] at hn
  unfold ht at h
  linarith only [mul_le_mul_of_nonneg_left hn hT,h,mul_nonneg he.le (sq_nonneg (T-‖v‖))]

lemma peak (hs : IsCompact S) (hu : u ∈ A.extend S) (hh : Touch (A.extend S) u v) :
    ∃ F : Set (E × ℝ), A.down u ∈ convexHull ℝ F ∧
      (∀ w ∈ F, A.up w ∈ S ∧ Touch (A.core S) w (v-A.grad u.1)) ∧
      ∃ z ∈ S, A.down z ∈ F ∧ u.2 ≤ z.2 ∧ ∀ w ∈ F, (A.up w).2 ≤ z.2 := by
  let V := v-A.grad u.1
  let F := {w ∈ A.down '' S | price V w = price V (A.down u)}
  have ht := A.pull hu hh
  have hf : A.down u ∈ convexHull ℝ F := face (A.located hu hh) ht
  have hc := A.cont
  have hk : IsCompact F := (hs.image (show Continuous A.down by unfold down;fun_prop)).inter_right
    (isClosed_eq (show Continuous (price V) by unfold price;fun_prop) continuous_const)
  have hw : F.Nonempty := by
    by_contra! hn
    rw [hn,convexHull_empty] at hf
    exact hf
  have hl : ∀ w ∈ F, A.up w ∈ S ∧ Touch (A.core S) w V := by
    intro w h
    obtain ⟨⟨z,hz,rfl⟩,hi⟩ := h
    refine ⟨by rw [A.up_down];exact hz,?_⟩
    intro x hx
    rw [hi]
    exact ht _ hx
  obtain ⟨w,hw',hmax⟩ := hk.exists_isMaxOn hw
    (show Continuous (fun u => (A.up u).2) by unfold up;fun_prop).continuousOn
  exact ⟨F,hf,hl,A.up w,(hl w hw').1,by rw [A.down_up];exact hw',
    A.upper (isMaxOn_iff.mp hmax) hf,isMaxOn_iff.mp hmax⟩

end Axis
