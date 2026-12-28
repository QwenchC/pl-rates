import Papers.MirrorSlide
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

def BackTest (B : Seed p ℓ β L) (c : ℝ) :=
  ∀ t∈Icc (-B.z) 0, (1+t^2)*B.S t≤c+t*B.v

lemma back_deriv (ht : t∈B.arcSet) (hr : B.S B.z<1) (hc : B.S B.z<c)
    (hb : (1+t^2)*B.S t≤c+t*B.v) (he : T t=0)
    (ho : Ω p ℓ T t=B.U T t*(B.back T c t-B.j T t)) : deriv T t<0 := by
  have h := room ht hr
  have hj : B.back T c t ≤ B.j T t := by
    rw [j,back,he,div_le_div_iff₀ (sub_pos.mpr ((B.run.s_max ht).trans_lt hc))
      (sub_pos.mpr h.angle)]
    linarith only [hb]
  have hu : 0<B.U T t := by rw [U,he,mul_zero,add_zero];exact h.rv_pos
  have hx := mul_nonpos_of_nonneg_of_nonpos hu.le (sub_nonpos.mpr hj)
  rw [←ho,Ω,he,mul_zero,zero_div] at hx
  apply neg_of_mul_neg_left _ h.hw.le
  linarith only [hx,mul_pos B.run.hp h.hr]

lemma nn (hr : B.S B.z<1) (hc : B.S B.z<c) (hu : B.z<u)
    (hk : BackTest B c) (ht : t∈B.arcSet) : 0<ray B c u t := by
  rcases le_total 0 t with h|h
  · exact h.trans_lt (line hr hc hu ⟨h,ht.2⟩)
  have he : 0<u := B.run.hz.trans hu
  have ss : Icc (-B.z) 0 ⊆ B.arcSet := Icc_subset_Icc_right B.run.hz.le
  let T := ray B c u
  have hd (t : ℝ) (ht : t∈B.arcSet) : HasDerivAt T (deriv T t) t :=
    (angular_deriv ht hr (positive hr hc he ht)).1.hasDerivAt
  refine backward (f:=T) (fun _ hs => (hd _ (ss hs)).continuousAt)
    (line hr hc hu ⟨le_rfl,B.run.hz.le⟩) ?_ (show t∈Icc (-B.z) 0 from ⟨ht.1,h⟩)
  intro s hs h
  exact ⟨_,back_deriv (ss hs) hr hc (hk _ hs) h (ode (ss hs) hr hc
    (positive hr hc he (ss hs))),hd _ (ss hs)⟩

end PL01.Family.PG.Transfer.Seed.Mirror
