import Family.OShift
/-! A quadratic lower barrier at the endpoint survives the lifting operation. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

variable {ε T t s : ℝ} {o z y : E} {S : Set (E × ℝ)}
omit [CompleteSpace E]

def ht (ε t : ℝ) := ε*t^2/2
def wall (ε T : ℝ) (o x : E) := ht ε T+T*‖x-o‖+‖x-o‖^2/(2*ε)

omit [InnerProductSpace ℝ E] in
lemma wall_sq (he : 0 < ε) (T : ℝ) (o x : E) :
    wall ε T o x=(ε*T+‖x-o‖)^2/(2*ε) := by
  unfold wall ht
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
lemma wall_at (ε T : ℝ) (o : E) : wall ε T o o=ht ε T := by simp [wall]

omit [InnerProductSpace ℝ E] in
lemma wall_trans (he : 0 < ε) (hs : 0 ≤ s) (h : ‖o-z‖ ≤ ε*(T-s)) (x : E) :
    wall ε s z x ≤ wall ε T o x := by
  rw [wall_sq he,wall_sq he]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
  linarith only [h,norm_sub_le_norm_sub_add_norm_sub x o z]

lemma norm_plane (x : E) : ∃ v, ⟪v,x⟫=‖x‖ ∧ ∀ y : E, ⟪v,y⟫ ≤ ‖y‖ := by
  rcases (norm_nonneg x).eq_or_lt with hh|hh
  · exact ⟨0,by rw [inner_zero_left,hh],fun _ => by rw [inner_zero_left];positivity⟩
  refine ⟨‖x‖⁻¹ • x,?_,fun y => ?_⟩
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  apply (real_inner_le_norm _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hh.ne',one_mul]

lemma wall_support (he : 0 < ε) (hT : 0 ≤ T) (o z : E) :
    ∃ v : E, ∀ y, wall ε T o z+⟪v,y-z⟫+‖y-z‖^2/(2*ε) ≤ wall ε T o y := by
  obtain ⟨v,hv,hb⟩ := norm_plane (z-o)
  refine ⟨T • v+ε⁻¹ • (z-o),fun y => ?_⟩
  have hi := hb (y-o)
  rw [show y-o=z-o+(y-z) by abel,inner_add_right,hv,show z-o+(y-z)=y-o by abel] at hi
  have hq : ‖y-o‖^2=‖z-o‖^2+2*⟪z-o,y-z⟫+‖y-z‖^2 := by
    rw [show y-o=z-o+(y-z) by abel,norm_add_sq_real]
  rw [wall,wall,inner_add_left,real_inner_smul_left,real_inner_smul_left,hq]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg he.le hT)]

lemma planar {S : Set (E × ℝ)} {x : E × ℝ} {v : E} (h : Touch S x v) :
    Touch (convexHull ℝ S) x v := by
  intro z hz
  apply hull_ind (P:=fun u => price v x ≤ price v u) (fun _ hw => h _ hw) _ hz
  intro u hu w hw a b ha hb he
  rw [price_mix]
  linarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hw hb,
    congrArg (fun t => t*price v x) he]

lemma wall_convex (he : 0 < ε) (hT : 0 ≤ T) (h : ∀ u ∈ S, wall ε T o u.1 ≤ u.2) :
    ∀ u ∈ convexHull ℝ S, wall ε T o u.1 ≤ u.2 := by
  intro u hu
  obtain ⟨v,hv⟩ := wall_support he hT o u.1
  have ht : Touch S (u.1,wall ε T o u.1) v := by
    rw [touch_iff]
    intro w hw
    exact (le_add_of_nonneg_right (show 0 ≤ ‖w.1-u.1‖^2/(2*ε) by positivity)).trans
      ((hv _).trans (h w hw))
  simpa using touch_iff.mp (planar ht) u hu

lemma Axis.preserve (A : Axis E ε) (hT : 0 ≤ T) (h : ∀ u ∈ S, wall ε T o u.1 ≤ u.2) :
    ∀ u ∈ A.extend S, wall ε T o u.1 ≤ u.2 := by
  apply wall_convex A.level.pos hT
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv⟩ := wall_support A.level.pos hT o u.1
  have ht : Touch (A.down '' S) (u.1,wall ε T o u.1-A.φ u.1) (v-A.grad u.1) := by
    rw [touch_iff]
    rintro _ ⟨w,hw,rfl⟩
    have hr := A.rem_le u.1 w.1
    simp only [Axis.down,inner_sub_left]
    unfold Axis.rem at hr
    linarith only [hr,h w hw,hv w.1]
  have hh := touch_iff.mp (planar ht) u hu
  simp only [sub_self,inner_zero_right] at hh
  simp only [Axis.up]
  linarith only [hh]

omit [InnerProductSpace ℝ E] in
lemma wall_min (he : 0 < ε) (hT : 0 ≤ T) (o x : E) :
    ht ε T ≤ wall ε T o x := by
  unfold wall
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

omit [InnerProductSpace ℝ E] in
lemma wall_lt (he : 0 < ε) (hT : 0 ≤ T) (h : y ≠ z) :
    ht ε T < wall ε T z y := by
  unfold wall
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) (lt_add_of_pos_right _ (by positivity))
