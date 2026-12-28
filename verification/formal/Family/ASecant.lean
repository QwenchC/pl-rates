import Family.AContact
/-! One-sided velocity estimates under only pointwise convergence. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]
open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


namespace Net
variable (h : Net g H b (Icc 0 b) B D)
include h

lemma left_est (ht : t ∈ Ioo 0 b) (hs : s ∈ Ico 0 t) :
    ‖D s-D t-(t-s) • unit (center g (prior B t))‖ ≤
      (t-s)*rangeCost g (B s) (prior B t) := by
  have hf := h.left t
  have hx := (h.open_cont ht).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio t))
  have hu := ((unit_cont.comp (center_cont g)).tendsto _).comp hf
  have hv := ((range_cont g).tendsto _).comp
    ((tendsto_const_nhds (x:=B s)).prodMk_nhds hf)
  have hd : Tendsto (fun r : ℝ => r-s) (𝓝[<] t) (𝓝 (t-s)) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds).sub_const s
  apply le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.sub hx).sub (hd.smul hu)).norm (hd.mul hv)
  filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
  exact h.secant _ ⟨hs.1,hs.2.le.trans ht.2.le⟩ _
    ⟨hs.1.trans hr.1.le,hr.2.le.trans ht.2.le⟩ hr.1.le _ (right_mem_Icc.mpr hr.1.le)

lemma right_est (ht : t ∈ Ioo 0 b) (hs : s ∈ Ioc t b) :
    ‖D t-D s-(s-t) • unit (center g (after B t))‖ ≤
      (s-t)*rangeCost g (after B t) (B s) := by
  have hf := h.right t
  have hx := (h.open_cont ht).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi t))
  have hu := ((unit_cont.comp (center_cont g)).tendsto _).comp hf
  have hv := ((range_cont g).tendsto _).comp (hf.prodMk_nhds (tendsto_const_nhds (x:=B s)))
  have hd : Tendsto (fun r : ℝ => s-r) (𝓝[>] t) (𝓝 (s-t)) :=
    (tendsto_id'.mpr nhdsWithin_le_nhds).const_sub s
  apply le_of_tendsto_of_tendsto
    ((hx.sub tendsto_const_nhds).sub (hd.smul hu)).norm (hd.mul hv)
  filter_upwards [Ioo_mem_nhdsGT hs.1] with r hr
  exact h.secant _ ⟨ht.1.le.trans hr.1.le,hr.2.le.trans hs.2⟩ _
    ⟨ht.1.le.trans hs.1.le,hs.2⟩ hr.2.le _ (left_mem_Icc.mpr hr.2.le)

omit h [InnerProductSpace ℝ E] in
lemma small_left (g : ι → E) {A : ι → ℝ} {l : Filter ℝ} (he : Tendsto B l (𝓝 A)) :
    Tendsto (fun r => rangeCost g (B r) A) l (𝓝 0) := by
  have hx : Tendsto (fun r => rangeCost g (B r) A) l (𝓝 (rangeCost g A A)) :=
    ((range_cont g).tendsto _).comp (he.prodMk_nhds (tendsto_const_nhds (x:=A)))
  simpa [rangeCost] using hx

omit h [InnerProductSpace ℝ E] in
lemma small_right (g : ι → E) {A : ι → ℝ} {l : Filter ℝ} (he : Tendsto B l (𝓝 A)) :
    Tendsto (fun r => rangeCost g A (B r)) l (𝓝 0) := by
  have hx : Tendsto (fun r => rangeCost g A (B r)) l (𝓝 (rangeCost g A A)) :=
    ((range_cont g).tendsto _).comp ((tendsto_const_nhds (x:=A)).prodMk_nhds he)
  simpa [rangeCost] using hx

lemma pre (ht : t ∈ Ioo 0 b) (i : ι) (hc : t^2/2+⟪g i,D t⟫=H i) :
    t ≤ ⟪g i,unit (center g (prior B t))⟫ := by
  have hd : Tendsto (fun s : ℝ => (s+t)/2-‖g i‖*rangeCost g (B s) (prior B t))
      (𝓝[<] t) (𝓝 t) := by
    have hx := (((tendsto_id'.mpr (nhdsWithin_le_nhds (a:=t) (s:=Iio t))).add_const t).div_const 2).sub
      ((small_left g (h.left t)).const_mul ‖g i‖)
    simpa only [id_eq,mul_zero,sub_zero,add_self_div_two] using hx
  apply le_of_tendsto hd
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  have he := (real_inner_le_norm (g i) _).trans
    (mul_le_mul_of_nonneg_left (h.left_est ht (Ioo_subset_Ico_self hs)) (norm_nonneg _))
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs.2)
  linarith only [he,hc,h.wall _ ⟨hs.1.le,hs.2.le.trans ht.2.le⟩ i]

lemma post (ht : t ∈ Ioo 0 b) (i : ι) (hc : t^2/2+⟪g i,D t⟫=H i) :
    ⟪g i,unit (center g (after B t))⟫ ≤ t := by
  have hd : Tendsto (fun s : ℝ => (s+t)/2+‖g i‖*rangeCost g (after B t) (B s))
      (𝓝[>] t) (𝓝 t) := by
    have hx := (((tendsto_id'.mpr (nhdsWithin_le_nhds (a:=t) (s:=Ioi t))).add_const t).div_const 2).add
      ((small_right g (h.right t)).const_mul ‖g i‖)
    simpa only [id_eq,mul_zero,add_zero,add_self_div_two] using hx
  apply ge_of_tendsto hd
  filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
  have he := (real_inner_le_norm (-g i) _).trans
    (mul_le_mul_of_nonneg_left (h.right_est ht (Ioo_subset_Ioc_self hs)) (norm_nonneg _))
  rw [inner_neg_left,norm_neg,inner_sub_right,inner_sub_right,real_inner_smul_right] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hs.1)
  linarith only [he,hc,h.wall _ ⟨ht.1.le.trans hs.1.le,hs.2.le⟩ i]

end Net
