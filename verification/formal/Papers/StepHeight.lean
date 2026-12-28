import Papers.StepValues
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

namespace Sheet
variable (C : Sheet E δ)

lemma moved (hδ : 0<δ) (hu : U∈C.P) (hU : ∀ w ∈ C.H, ⟪w.1,U⟫ ≤ ‖U‖^2)
    (hc : (C.opt x).2<1) : ⟪U,(C.opt x).1-x⟫ ≤ δ*‖U‖^2 := by
  let p := C.opt x
  have h := C.mem x
  have ht : ∃ t : ℝ, 0< t ∧ p.2+t*δ*‖U‖^2 ≤ 1 := by
    have h0 : 0 < 1-p.2 := sub_pos.mpr hc
    refine ⟨(1-p.2)/(1+δ*‖U‖^2),by positivity,?_⟩
    rw [mul_assoc,div_mul_eq_mul_div,←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith only [h0]
  obtain ⟨t,ht,hs⟩ := ht
  have hv : (p.1-t • U,p.2+t*δ*‖U‖^2) ∈ C.points := by
    refine ⟨C.P.sub_mem h.1 (C.P.smul_mem _ hu),⟨add_nonneg h.2.1.1 (by positivity),hs⟩,?_⟩
    intro w hw
    have hh : Wall δ w p.1 ≤ p.2 := h.2.2 _ hw
    simp only [Wall,inner_sub_right,real_inner_smul_right] at hh ⊢
    linarith only [hh,mul_le_mul_of_nonneg_left (hU w hw) (show 0≤ t*δ by positivity)]
  have h1 : p.2+⟪x-p.1,p.1-t • U-p.1⟫ ≤ p.2+t*δ*‖U‖^2 :=
    touch_iff.mp (C.support x) _ hv
  rw [sub_right_comm,sub_self,zero_sub,inner_neg_right,real_inner_smul_right,
    real_inner_comm U,inner_sub_right] at h1
  apply le_of_mul_le_mul_left _ ht
  change t*⟪U,p.1-x⟫ ≤ _
  rw [inner_sub_right]
  linarith only [h1]

lemma high (hd : 0<δ) (hw : (U,r)∈C.H) (hU : ∀ w ∈ C.H, ⟪w.1,U⟫ ≤ ‖U‖^2)
    (hx : ⟪U,x⟫ ≤ δ*(r+t-‖U‖^2)) (ht : 0≤ t) :
    1-δ^2*t ≤ (C.opt x).2 := by
  rcases (C.mem x).2.1.2.eq_or_lt with he|hl
  · rw [he];exact sub_le_self _ (by positivity)
  have h1 := C.moved hd (C.axes _ hw) hU hl
  rw [inner_sub_right] at h1
  have h2 := (C.mem x).2.2 (U,r) hw
  simp only [Wall] at h2
  linarith only [h2,mul_le_mul_of_nonneg_left h1 hd.le,mul_le_mul_of_nonneg_left hx hd.le]

end Sheet

end PL01.Family.Coin.Fixed.Core.Steps
