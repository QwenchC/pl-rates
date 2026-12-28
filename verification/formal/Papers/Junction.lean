import Papers.TransferAtZero
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)

def delta (z : ℝ) := 1+z^2-(1-ℓ)*z^2*L.G z
def ratio (z : ℝ) := (1-ℓ)*z*L.top z/(1+z^2)

lemma cdelta (h : t∈Ico (0:ℝ) 1) : ContinuousAt L.delta t := by
  unfold delta
  have := L.cG h
  fun_prop

lemma delta_eq (z : ℝ) : L.delta z=(1+z^2)*(1-L.ratio z) := by
  rw [delta,ratio,L.top_eq]
  field_simp

lemma ratio_strict : StrictMonoOn L.ratio (Ico (0:ℝ) 1) := by
  intro x hx y hy hxy
  have ht := hx.1.trans_lt hxy
  have hh := L.signs ht hy.2
  have hx' : |x|<1 := (abs_of_nonneg hx.1).trans_lt hx.2
  have hy' := regular ht hy.2
  have hs : L.top x<L.top y := by
    refine raise_on hxy hx' hy' (fun t u => (L.dtop u).continuousAt) ?_
    intro r hr
    have h1 := hx.1.trans_lt hr.1
    have h2 := hr.2.trans hy.2
    have h3 := regular h1 h2
    obtain ⟨ha,hb,_⟩ := L.signs h1 h2
    have hv := npos L.lt h3
    have hw := wpos h3
    have hl := sub_pos.mpr L.lt
    have ha' := zero_lt_one.trans ha
    exact ⟨_,L.dtop h3,by positivity⟩
  rw [ratio,ratio,div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : x*y<1 := (mul_le_of_le_one_right hx.1 hy.2.le).trans_lt hx.2
  have hi : x*(1+y^2)<y*(1+x^2) := by linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)]
  linarith only [mul_lt_mul_of_pos_left hi (mul_pos (sub_pos.mpr L.lt) hh.2.1),
    mul_le_mul_of_nonneg_right hs.le
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr L.lt.le) hx.1) (show 0≤1+y^2 by positivity))]

lemma negative : ∃ t∈Ioo (0:ℝ) 1, L.delta t<0 := by
  let f (t : ℝ) := R ℓ t*(1+t^2)-(1-ℓ)*t*(t*(1-t^2/3))
  have hc : Continuous f := by unfold f R W V w n;fun_prop
  have hn : f 1<0 := by
    simp [f,R,W,w]
    linarith [L.lt]
  obtain ⟨t,hi,h⟩ := ((show ∀ᶠ x in 𝓝[<] (1:ℝ),x∈Ioo (0:ℝ) 1 from Ioo_mem_nhdsLT zero_lt_one).and
    ((hc.continuousAt (x:=1)).continuousWithinAt (s:=Iio (1:ℝ)) |>.tendsto |>.eventually (gt_mem_nhds hn))).exists
  change f t<0 at h
  refine ⟨t,hi,?_⟩
  have e := L.lower_bound hi.1 hi.2
  rw [L.top_eq] at e
  apply lt_of_mul_lt_mul_left _ (Rp L.lt (regular hi.1 hi.2)).le
  unfold delta
  unfold f at h
  linarith only [h,mul_le_mul_of_nonneg_left e (mul_pos (sub_pos.mpr L.lt) hi.1).le]

structure Join (L : Frame p ℓ) (z : ℝ) : Prop where
  hz : 0<z
  hu : z<1
  eq : L.delta z=0

lemma Join.one {L : Frame p ℓ} (j : L.Join z) : L.ratio z=1 := by
  have h := j.eq
  rw [L.delta_eq] at h
  linarith only [(mul_eq_zero.mp h).resolve_left (by positivity)]

theorem junction : ∃! z, L.Join z := by
  obtain ⟨t,ht,hn⟩ := L.negative
  have h0 : 0<L.delta 0 := by simp [delta]
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc' ht.1.le
    (f:=L.delta) (fun _ h => (L.cdelta ⟨h.1,h.2.trans_lt ht.2⟩).continuousWithinAt)
    (show (0:ℝ)∈Icc (L.delta t) (L.delta 0) from ⟨hn.le,h0.le⟩)
  have j : L.Join v :=
    ⟨hv.1.lt_of_ne (by rintro rfl;linarith),hv.2.trans_lt ht.2,he⟩
  exact ⟨v,j,fun w k => L.ratio_strict.injOn ⟨k.hz.le,k.hu⟩ ⟨j.hz.le,j.hu⟩ (k.one.trans j.one.symm)⟩
end Frame
end PL01.Family.PG.Transfer
