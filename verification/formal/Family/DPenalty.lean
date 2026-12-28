import Family.DWitness
/-! Supporting slopes of a positive power of distance. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}

variable {K : Set (E × ℝ)} {u : E × ℝ} {μ α b C d : ℝ}

/-- Checking against all zero points is equivalent to checking the distance
because the powers are increasing. -/
def Tilt (K : Set (E × ℝ)) (α b : ℝ) (u : E × ℝ) (z g : E) :=
  ∀ v ∈ K, ∀ w : E, (w,0) ∈ K →
   u.2 + b*‖u.1-z‖^α + ⟪g,v.1-u.1⟫ ≤ v.2 + b*‖v.1-w‖^α

def Preserves (μ α : ℝ) (K : Set (E × ℝ)) :=
  ∀ u ∈ K, ∀ z, Foot K u.1 z → ∀ b : ℝ, 0 < b → ∀ g : E,
    Tilt K α b u z g → 2*μ*(u.2+b*‖u.1-z‖^α) ≤ ‖g‖^2

lemma projection (B : Body a K) (h : ∃ z, (z,0) ∈ K) (x : E) :
    ∃ z, Foot K x z := by
  let Z := {v | (v,(0:ℝ)) ∈ K}
  have hv : Convex ℝ Z := by
    intro v h1 w h2 c d hc hd he
    have hi := B.cvx (show (v,0) ∈ K from h1) (show (w,0) ∈ K from h2) hc hd he
    simpa [Z,Prod.smul_mk,Prod.mk_add_mk] using hi
  have hz : IsClosed Z := B.closed.preimage (show Continuous (fun v : E => (v,(0:ℝ))) by fun_prop)
  obtain ⟨z,hz',he⟩ := exists_norm_eq_iInf_of_complete_convex (show Z.Nonempty from h)
    hz.isComplete hv x
  exact ⟨z,hz',(norm_eq_iInf_iff_real_inner_le_zero hv hz').mp he⟩



lemma tangent_power (hr : 0 < r) (ht : 0 ≤ t) (hα : 1 ≤ α) :
    r^α + α*r^α/r^2 * (r*t-r^2) ≤ t^α := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ t/r-1 by linarith [div_nonneg ht hr.le]) hα
  rw [show 1+(t/r-1)=t/r by ring,div_rpow ht hr.le,le_div_iff₀ (by positivity)] at h
  convert! h using 1
  field_simp

def adjust (α b : ℝ) (x : E) : E := (α*(b*‖x‖^α)/‖x‖^2) • x

omit [CompleteSpace E] in
lemma tilt_of (hα : 1 ≤ α) (hb : 0 < b) (hz : Foot K u.1 z)
    (hr : 0 < ‖u.1-z‖) (hg : Support K 0 u g) :
    Tilt K α b u z (g+adjust α b (u.1-z)) := by
  intro v hv w hw
  have h := hg _ hv
  simp only [zero_smul,add_zero] at h
  have hi : ⟪u.1-z,v.1-u.1⟫ ≤ ‖u.1-z‖*‖v.1-w‖ - ‖u.1-z‖^2 := by
    have h0 := hz.2 w hw
    have h1 := real_inner_le_norm (u.1-z) (v.1-w)
    rw [←real_inner_self_eq_norm_sq]
    simp only [inner_sub_right] at h0 h1 ⊢
    linarith only [h0,h1]
  have ha : 0 < α := by linarith
  have hj := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ α*(b*‖u.1-z‖^α)/‖u.1-z‖^2 by positivity)
  rw [inner_add_left,adjust,real_inner_smul_left]
  have hk := mul_le_mul_of_nonneg_left (tangent_power hr (norm_nonneg (v.1-w)) hα) hb.le
  simp only [div_eq_mul_inv] at hj hk ⊢
  linarith only [h,hj,hk]

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma pow_half (x : E) (α : ℝ) : (‖x‖^2)^(α/2)=‖x‖^α := by
  rw [←rpow_natCast_mul (norm_nonneg x)]
  norm_num
  congr 1
  ring

omit [CompleteSpace E] in
lemma move_deriv (α b : ℝ) (hx : 0 < ‖x‖) (y : E) :
    HasDerivAt (fun s : ℝ => b*‖x+s • y‖^α) ⟪adjust α b x,y⟫ 0 := by
  have hF : HasDerivAt (fun s : ℝ => ‖x+s • y‖^2) (2*⟪x,y⟫) 0 := by
    have he (s : ℝ) : ‖x+s • y‖^2=‖x‖^2+s^2*‖y‖^2+2*s*⟪x,y⟫ := by
      rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      ring
    simp_rw [he]
    convert! ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖y‖^2)).const_add
      (‖x‖^2)).add (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const ⟪x,y⟫) using 1
    norm_num
  have hh := (hF.rpow_const (p:=α/2) (Or.inl (by simpa using sq_pos_of_pos hx |>.ne'))).const_mul b
  simp only [zero_smul,add_zero,pow_half,rpow_sub_one (sq_pos_of_pos hx).ne'] at hh
  convert! hh using 1
  rw [adjust,real_inner_smul_left]
  ring

omit [CompleteSpace E] in
lemma tilt_only (hc : Convex ℝ K) (hu : u ∈ K) (hz : Foot K u.1 z)
    (hr : 0 < ‖u.1-z‖) (hg : Tilt K α b u z g) :
    Support K 0 u (g-adjust α b (u.1-z)) := by
  intro v hv
  rw [zero_smul,add_zero,inner_sub_left]
  have hi := (move_deriv α b hr (v.1-u.1)).tendsto_slope_zero_right
  have hh : u.2+⟪g,v.1-u.1⟫-v.2 ≤ ⟪adjust α b (u.1-z),v.1-u.1⟫ := by
    apply ge_of_tendsto hi
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hs ht
    change 0 < s at hs
    change s < 1 at ht
    have he := hg _ (hc hu hv (sub_nonneg.mpr ht.le) hs.le (sub_add_cancel _ _)) z hz.1
    simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul] at he
    rw [show (1-s) • u.1+s • v.1-u.1=s • (v.1-u.1) by module,
       show (1-s) • u.1+s • v.1-z=u.1-z+s • (v.1-u.1) by module,
       real_inner_smul_right] at he
    simp only [zero_add,zero_smul,add_zero,smul_eq_mul,←div_eq_inv_mul,
      le_div_iff₀ hs]
    linarith only [he]
  linarith only [hh]
