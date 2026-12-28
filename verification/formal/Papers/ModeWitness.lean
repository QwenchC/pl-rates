import Papers.ModeStraight
import Papers.ModeRadius
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Frame.Spot
variable {L : Frame p ℓ} (D : L.Spot z)
include D

theorem round_witness (hz : 0<z) (hg : 0<L.delta z) :
    ∃ B : Seed p ℓ (L.rβ z) (L.rL z),B.Radial ∧ B.z=z ∧ B.S (-z)=L.α z ∧ B.F (-z)=z*L.d z := by
  have h0 := mul_pos hz D.dp
  have ha : 0≤L.α z := mul_nonneg D.dp.le D.rad_nn
  obtain ⟨S,F,U,hS,hF,hs,hf⟩ := L.arc hz D.hu ha h0.le (add_pos_of_nonneg_of_pos ha h0)
  rw [L.top_eq] at hs
  rw [L.bot_eq] at hf
  have e : S z=L.rρ z := by rw [hs,α,rρ];ring
  have hp : 0<L.α z := mul_pos D.dp (D.radial_root.pos hg)
  refine ⟨⟨z,z,0,S,F,U,D.rad_hi hz,le_rfl,le_rfl,hF.symm ▸ h0,?_,?_,?_,?_,?_⟩,⟨rfl,rfl,hS.symm ▸ hp⟩,rfl,hS,hF⟩
  · rw [Q,hS,hF,α,rβ];ring
  · rw [P,hS,hF]
    linear_combination z*D.d_eq
  · rw [e,hS]
    linear_combination -D.stop
  · rw [e,hS]
    linear_combination -z*D.stop
  rw [hf,hF,rL,α]
  ring

theorem straight_witness (hz : 0<z) (hg : 0<L.delta z) :
    ∃ B : Seed p ℓ (L.sβ z) (L.sL z),B.Straight ∧ B.z=z ∧ B.v=L.o z/z := by
  let v := L.o z/z
  let b := L.sβ z-ℓ
  let h := v*(1-b*z^2*L.G z)
  have e : v*z=L.o z := div_mul_cancel₀ _ hz.ne'
  have hv : z≤v := (le_div_iff₀ hz).mpr (by rw [← sq];exact D.o_ge)
  have h1 := op L z
  have h2 := sub_pos.mpr L.lt
  have eb : b=(1-ℓ)/(1+L.o z) := by simp [b,sβ]
  have hb : 0<b := eb.symm ▸ div_pos h2 h1
  have h3 : 0≤h := by
    apply mul_nonneg (hz.trans_le hv).le
    apply sub_nonneg.mpr
    rw [eb,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ h1,one_mul]
    exact D.mass.trans (add_le_add le_rfl D.o_ge)
  have h0 := mul_pos hb (hz.trans_le hv)
  obtain ⟨S,F,U,hS,hF,hs,hf⟩ := L.arc hz D.hu (le_refl 0) h0.le (by simpa using h0)
  rw [L.top_eq,mul_zero,zero_add] at hs
  rw [mul_zero,zero_add] at hf
  have he : S z=b*L.o z*L.G z := by rw [hs,← e];ring
  have ht : z<v := by
    have h4 := o_identity L z
    have hk := mul_pos (wpos D.abs) hg
    have hu := pos_of_mul_pos_left (h4.trans_gt hk)
      (add_nonneg (add_nonneg (o_pos L z).le (sq_nonneg _)) D.line_pos.le)
    exact (lt_div_iff₀ hz).mpr (by rw [← sq];exact sub_pos.mp hu)
  refine ⟨⟨z,v,h,S,F,U,D.s_hiL hz,hv,h3,hF.symm ▸ h0,?_,?_,?_,?_,?_⟩,⟨ht,hS⟩,rfl,rfl⟩
  · rw [Q,hS,hF,first]
    rw [← eb,← e];ring
  · rw [P,hS,hF,mul_zero,sub_zero]
  · rw [he,hS,mul_zero,sub_zero]
    have h4 := straight L z
    unfold line w at h4
    change b*L.o z*L.G z+z*(v*(1-b*z^2*L.G z))=1
    rw [eb,show z*(v*(1-(1-ℓ)/(1+L.o z)*z^2*L.G z))=
      L.o z*(1-(1-ℓ)/(1+L.o z)*z^2*L.G z) by rw [← e];ring]
    field_simp
    linear_combination h4
  · rw [he,hS,mul_zero,sub_zero,← e]
    unfold h
    ring
  have h5 : (1+L.o z)/(1-ℓ)=1/b := by rw [eb,one_div,inv_div]
  rw [hf,hF,sL,h5]
  unfold h
  have := hb.ne'
  field_simp
end Frame.Spot
end PL01.Family.PG.Transfer
