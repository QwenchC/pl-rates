import Family.IPPrice
/-! Closed form of the extremal velocity in the plane of the two gradients. -/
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

variable {g w e : E} {G H J W b z : ℝ}

def ordinate (z : ℝ) := √(1-z^2)

def height (G H W b t : ℝ) := max (H/W) (b*t/G)

def rate (G H J W b t : ℝ) :=
  H*height G H W b t+J*ordinate (height G H W b t)

structure Disk (G H J W : ℝ) : Prop where
  g : 0 < G
  j : 0 ≤ J
  w : 0 ≤ W
  hyp : H^2+J^2=W^2

namespace Disk
variable (d : Disk G H J W)
include d

lemma bd : H ≤ W := by nlinarith [d.hyp,d.w]

lemma ratio : H/W ≤ 1 := by
  rcases d.w.eq_or_lt with h|h
  · rw [←h,div_zero];norm_num
  rw [div_le_iff₀ h];linarith only [d.bd]

lemma first (hz : z=H/W) (hn : 0 ≤ z) :
    H*z+J*ordinate z=W := by
  rcases d.w.eq_or_lt with hw|hw
  · have hj : J=0 := by nlinarith only [d.hyp,hw,sq_nonneg H]
    simp [hz,←hw,hj]
  have h : J*ordinate z = W*(1-z^2) := by
    have h1 : 0 ≤ 1-z^2 := by nlinarith only [d.ratio,hz,hn]
    have he : (J*ordinate z)^2=(W*(1-z^2))^2 := by
      rw [mul_pow,ordinate,sq_sqrt h1,mul_pow]
      have eq : W*z=H := by rw [hz,mul_div_cancel₀ _ hw.ne']
      have h2 := d.hyp
      rw [←eq] at h2
      linarith only [congrArg (fun x => x*(1-z^2)) h2]
    exact (sq_eq_sq₀ (mul_nonneg d.j (sqrt_nonneg _)) (by positivity)).mp he
  rw [h]
  have eq : W*z=H := by rw [hz,mul_div_cancel₀ _ hw.ne']
  rw [←eq]
  ring

lemma slope (hz : H/W ≤ z) (hn : 0 ≤ z) (hlt : z < 1) :
    H ≤ J*z/ordinate z := by
  have hy : 0 < 1-z^2 := by nlinarith
  have ho : 0 < ordinate z := sqrt_pos_of_pos hy
  rcases d.w.eq_or_lt with hw|hw
  · have h : H=0 := by nlinarith only [d.hyp,hw,sq_nonneg J]
    rw [h]
    exact div_nonneg (mul_nonneg d.j hn) ho.le
  rcases le_or_gt H 0 with h|h
  · exact h.trans (div_nonneg (mul_nonneg d.j hn) ho.le)
  rw [le_div_iff₀ ho]
  rw [div_le_iff₀ hw] at hz
  have hh := pow_le_pow_left₀ h.le hz 2
  apply le_of_sq_le_sq _ (mul_nonneg d.j hn)
  rw [mul_pow,ordinate,sq_sqrt hy.le,mul_pow]
  linarith only [hh,congrArg (fun x => x*z^2) d.hyp]

end Disk

variable {f : E}

structure Axes (x y e f : E) (G H J W : ℝ) : Prop extends Disk G H J W where
  axis : x=G • e
  unit : ‖e‖=1
  other : y=H • e+f
  perp : ⟪e,f⟫=0
  dist : ‖f‖=J
  len : ‖y‖=W

def vel (e f : E) (J z : ℝ) := z • e + (ordinate z/J) • f

namespace Axes
variable (d : Axes g w e f G H J W)
include d

omit [CompleteSpace E] in
lemma sum (x y : ℝ) :
    ‖x • e + y • f‖^2=x^2+(y*J)^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,d.perp,
    norm_smul,norm_smul,d.unit,d.dist,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs]
  ring

omit [CompleteSpace E] in
lemma short (hn : 0 ≤ z) (hz : z ≤ 1) : ‖vel e f J z‖ ≤ 1 := by
  have h1 : 0 ≤ 1-z^2 := by nlinarith
  apply le_of_sq_le_sq _ zero_le_one
  rw [vel,d.sum]
  rcases d.j.eq_or_lt with h|h
  · rw [←h,mul_zero];nlinarith
  rw [div_mul_cancel₀ _ h.ne',ordinate,sq_sqrt h1]
  linarith

omit [CompleteSpace E] in
lemma primary (z : ℝ) : ⟪g,vel e f J z⟫ = G*z := by
  rw [d.axis,vel,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,d.unit,d.perp]
  ring

omit [CompleteSpace E] in
lemma secondary (z : ℝ) : ⟪w,vel e f J z⟫ = H*z+J*ordinate z := by
  rw [d.other,vel,inner_add_left,real_inner_smul_left,inner_add_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,d.unit,d.dist,d.perp,real_inner_comm e f,d.perp]
  rcases d.j.eq_or_lt with h|h
  · rw [←h];ring
  field_simp
  ring

omit [CompleteSpace E] in
lemma active (hn : 0 ≤ z) (hz : z < 1) (hb : H/W ≤ z) :
    ∃ l : ℝ, 0 ≤ l ∧ ‖w+l • g‖ = H*z+J*ordinate z + l*(G*z) := by
  have hy : 0 < 1-z^2 := by nlinarith
  have ho : 0 < ordinate z := sqrt_pos_of_pos hy
  let r := J/ordinate z
  have hr : 0 ≤ r := div_nonneg d.j ho.le
  have hh : H ≤ r*z := by rw [show r*z=J*z/ordinate z by unfold r;ring];exact d.slope hb hn hz
  let l := (r*z-H)/G
  have he : l*G=r*z-H := div_mul_cancel₀ _ d.g.ne'
  refine ⟨l,div_nonneg (sub_nonneg.mpr hh) d.g.le,?_⟩
  have h1 : w+l • g=(r*z) • e + (1:ℝ) • f := by
    rw [d.other,d.axis,smul_smul,he]
    module
  have h2 : J=r*ordinate z := (div_mul_cancel₀ _ ho.ne').symm
  have hy2 : (ordinate z)^2=1-z^2 := sq_sqrt hy.le
  have eq : ‖w+l • g‖=r := by
    apply (sq_eq_sq₀ (norm_nonneg _) hr).mp
    rw [h1,d.sum,one_mul,h2]
    linarith only [congrArg (fun x => r^2*x) hy2]
  rw [eq,←mul_assoc l,he,h2]
  linarith only [congrArg (fun x => r*x) hy2]

omit [CompleteSpace E] in
theorem cap (hb : 0 ≤ b) (hG : b ≤ G) :
    Arc g w b (rate G H J W b) (fun t => vel e f J (height G H W b t)) := by
  have hz (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ height G H W b t ∧ height G H W b t ≤ 1 := by
    unfold height
    exact ⟨le_max_of_le_right (div_nonneg (mul_nonneg hb ht.1) d.g.le),max_le d.ratio
      ((div_le_iff₀ d.g).mpr (by linarith only [hG,mul_le_mul_of_nonneg_left ht.2 hb]))⟩
  refine ⟨by unfold height vel ordinate;fun_prop, fun t ht =>
    d.short (hz t ht).1 (hz t ht).2,?_,fun _ => d.secondary _,?_⟩
  · intro t _
    rw [d.primary,mul_comm G]
    exact (div_le_iff₀ d.g).mp (le_max_right _ _)
  · intro t ht
    rcases le_or_gt (b*t/G) (H/W) with h|h
    · refine ⟨0,le_rfl,?_⟩
      rw [zero_smul,add_zero,d.len,zero_mul,add_zero]
      exact (d.first (max_eq_left h) (hz t (Ico_subset_Icc_self ht)).1).symm
    have he : height G H W b t=b*t/G := max_eq_right h.le
    have hs : b*t/G < 1 := by
      rw [div_lt_iff₀ d.g]
      linarith only [mul_lt_mul_of_pos_left ht.2 d.g,mul_le_mul_of_nonneg_right hG ht.1]
    obtain ⟨l,hl,eq⟩ := d.active (div_nonneg (mul_nonneg hb ht.1) d.g.le) hs h.le
    rw [mul_div_cancel₀ _ d.g.ne'] at eq
    exact ⟨l,hl,by rw [rate,he];exact eq⟩

end Axes

/-- This scalar profile needs only the two norms and the cross entry. -/
def profile (g w : E) (b : ℝ) :=
  let H := ⟪g,w⟫/‖g‖
  rate ‖g‖ H (√(‖w‖^2-H^2)) ‖w‖ b

omit [CompleteSpace E] in
theorem velocity (hb : 0 < b) (hg : b ≤ ‖g‖) (w : E) :
    ∃ U, Arc g w b (profile g w b) U := by
  have hp := hb.trans_le hg
  let e := ‖g‖⁻¹ • g
  let H := ⟪g,w⟫/‖g‖
  let f := w-H • e
  have he : ‖e‖=1 := by
    rw [show e=‖g‖⁻¹ • g from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_cancel₀ hp.ne']
  have eh : ⟪e,w⟫ = H := by unfold e H;rw [real_inner_smul_left,div_eq_inv_mul]
  have hf : ⟪e,f⟫=0 := by
    unfold f
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,eh,he]
    ring
  have h2 : H^2+‖f‖^2=‖w‖^2 := by
    unfold f
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm e w,eh,
      norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have d : Axes g w e f ‖g‖ H ‖f‖ ‖w‖ :=
    ⟨⟨hp,norm_nonneg _,norm_nonneg _,h2⟩, by unfold e;rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul],
      he, by unfold f;abel, hf, rfl, rfl⟩
  have hJ : √(‖w‖^2-H^2) = ‖f‖ :=
    by rw [show ‖w‖^2-H^2=‖f‖^2 by linarith,sqrt_sq (norm_nonneg _)]
  change ∃ U, Arc g w b (rate _ H _ _ _) U
  rw [hJ]
  exact ⟨_,d.cap hb.le hg⟩
