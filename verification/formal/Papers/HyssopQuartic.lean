import Papers.HyssopTrig
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Seventh
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {z v h : ℝ}

def z₀ := starZ P
def v₀ := Family.root P z₀
def quartic (x : ℝ) := x^4+5*x^3-3*x^2+7*x-2
lemma z_range : z₀∈Ioo (0:ℝ) 1 := star_interval _
lemma v_formula : v₀=(1-z₀^2)/(2*z₀) := by
  have h := z_range.1
  rw [v₀,z₀,← star_root,starV,m,n]
  unfold z₀ at h
  field_simp

lemma half_angle :
    (1-z₀)/(1+z₀)=2*(v₀-z₀)/(4+v₀*z₀) := by
  have hz := z_range.1
  have hv : 0<v₀ := root_pos P hz.le
  have hu : tau P z₀=z₀⁻¹ := by
    rw [← one_div,eq_div_iff hz.ne',mul_comm]
    exact star_product P
  have h := root_angle P hz.le
  rw [hu,arctan_inv_of_pos hz,angle,index] at h
  have he : arctan 1-arctan z₀=arctan (v₀/2)-arctan (z₀/2) := by
    rw [arctan_one,v₀]
    linarith only [h]
  rw [PL01.Numeric.diff zero_le_one hz.le,PL01.Numeric.diff (by positivity) (by positivity),one_mul] at he
  rw [arctan_strictMono.injective he]
  field_simp
  ring

theorem root_polynomial : quartic z₀=0 := by
  have hi := half_angle
  have hz := z_range.1
  have hv : 0<v₀ := root_pos P hz.le
  field_simp at hi
  rw [v_formula] at hi
  field_simp at hi
  unfold quartic
  linarith only [hi]

lemma strict_poly : StrictMonoOn quartic (Icc (0:ℝ) 1) := by
  intro x hx y hy h
  have hp : 0<7-3*(x+y) := by linarith [hx.2,hy.2]
  unfold quartic
  linarith only [mul_pos hp (sub_pos.mpr h),pow_le_pow_left₀ hx.1 h.le 4,
    pow_le_pow_left₀ hx.1 h.le 3]

theorem unique_root (hx : z∈Icc (0:ℝ) 1) : quartic z=0 ↔ z=z₀ :=
  ⟨fun h => strict_poly.injOn hx (Ioo_subset_Icc_self z_range) (h.trans root_polynomial.symm),
   fun h => h.symm ▸ root_polynomial⟩

lemma z_bounds : z₀∈Ioo (0.304035202063780368:ℝ) 0.304035202063780369 := by
  have hz := Ioo_subset_Icc_self z_range
  constructor
  · apply (strict_poly.lt_iff_lt (by norm_num [mem_Icc]) hz).mp
    rw [root_polynomial];norm_num [quartic]
  apply (strict_poly.lt_iff_lt hz (by norm_num [mem_Icc])).mp
  rw [root_polynomial];norm_num [quartic]

end PL01.Family.Seventh
