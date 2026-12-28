import Family.Perspective
/-! Verification for every supporting subgradient, including the boundary. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Tilt
variable (K : Tilt)

theorem normal {x v : R2} (hx : x ∈ box) (hv : K.prob.Sub x v) {z : R2} (hz : z ∈ box) :
    ⟪v,z-x⟫ ≤ ⟪K.slope x,z-x⟫ := by
  let y (t : ℝ) := (1-t) • x + t • z
  have hy : y 0 = x := by simp [y]
  have hd := (K.den_pos hx.1).ne'
  have ca : ContinuousAt (fun t => ⟪K.slope (y t),z-x⟫) 0 := by
    simp only [dot]
    change ContinuousAt (fun t => K.ds (y t 0) (y t 1) * _ + K.du (y t 0) (y t 1) * _) 0
    have cy : Continuous y := by unfold y; fun_prop
    have h₁ : K.den (y 0 0) ≠ 0 := by rw [hy]; exact hd
    unfold ds du den at *
    fun_prop (disch := positivity)
  have h := ca.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [hy] at h
  apply ge_of_tendsto h
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hm : y t ∈ box := box_cvx hx hz (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
  have lo := hv (y t) hm
  have hi := K.support hm x hx
  rw [show y t-x=t • (z-x) by unfold y;module,real_inner_smul_right] at lo
  rw [show x-y t=-(t • (z-x)) by unfold y;module,inner_neg_right,real_inner_smul_right] at hi
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [lo,hi]

lemma signs {s u : ℝ} (hs : s ≤ 1) :
    (s=1 → 0 ≤ s+K.ds s u) ∧ (u=1 → 0 ≤ K.l*u+K.b+K.du s u) := by
  have hC := K.Cp
  have ht := K.ht
  have h := K.den_pos hs
  constructor
  · intro he
    have hl : 0 ≤ K.ds s u := by unfold ds; positivity
    linarith
  · intro he
    subst u
    norm_num [du,b]
    linarith [K.hw,div_pos hC h]

lemma normal_sq {s f g v : ℝ} (hs : s ≤ 1) (plus : s=1 → 0 ≤ f+g)
    (h : ∀ r ≤ 1, v*(r-s) ≤ g*(r-s)) :
    (f+g)^2 ≤ (f+v)^2 := by
  have hp : g ≤ v := by linarith only [h (s-1) (by linarith)]
  rcases hs.eq_or_lt with he|hl
  · exact pow_le_pow_left₀ (plus he) (by linarith) 2
  · have hh : v ≤ g := le_of_mul_le_mul_right (h 1 le_rfl) (by linarith)
    rw [hp.antisymm hh]

theorem norm_increase {x v : R2} (hx : x ∈ box) (hv : K.prob.Sub x v) :
    (x 0+K.ds (x 0) (x 1))^2 + (K.l*x 1+K.b+K.du (x 0) (x 1))^2 ≤
      ‖K.prob.f.g x+v‖^2 := by
  rw [norm2]
  change _ ≤ (x 0+v 0)^2+(K.l*x 1+K.b+v 1)^2
  have hh := K.signs (u := x 1) hx.1
  refine add_le_add (normal_sq hx.1 hh.1 ?_) (normal_sq hx.2 hh.2 ?_)
  · intro r hr
    have h := K.normal hx hv (z := !₂[r,x 1]) ⟨hr,hx.2⟩
    rw [dot,dot] at h
    change v 0*(r-x 0)+v 1*(x 1-x 1) ≤ K.ds (x 0) (x 1)*(r-x 0)+K.du (x 0) (x 1)*(x 1-x 1) at h
    simpa only [sub_self,mul_zero,add_zero] using h
  · intro r hr
    have h := K.normal hx hv (z := !₂[x 0,r]) ⟨hx.1,hr⟩
    rw [dot,dot] at h
    change v 0*(x 0-x 0)+v 1*(r-x 1) ≤ K.ds (x 0) (x 1)*(x 0-x 0)+K.du (x 0) (x 1)*(r-x 1) at h
    simpa only [sub_self,mul_zero,zero_add] using h

end Tilt
end PL01.Family.PG
