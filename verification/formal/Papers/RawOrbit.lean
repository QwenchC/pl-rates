import Papers.TransferDerivs
/-! Undo the square roots in the transfer. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
variable {S F : ℝ → ℝ}

lemma w_even (z : ℝ) : W (-z)=W z := by simp [W,w]
lemma v_even (ℓ z : ℝ) : V ℓ (-z)=V ℓ z := by simp [V,n]

lemma Run.unscale (U : Run p ℓ X Y) (hl : ℓ<1) (ht : |t|<1) :
    HasDerivAt (fun v => X v/W v)
      (t*(X t/W t)/w t+(Y t/V ℓ t)/n ℓ t) t ∧
    HasDerivAt (fun v => Y v/V ℓ v)
      (p*(X t/W t)/w t+ℓ*t*(Y t/V ℓ t)/n ℓ t) t := by
  have hw := wp ht
  have hv := vp hl ht
  constructor
  · convert! (U.dx t ht).div (dw ht) hw.ne' using 1
    rw [show w t=W t^2 from (ws ht).symm,
        show n ℓ t=V ℓ t^2 from (vs hl ht).symm,B]
    field_simp
    ring
  convert! (U.dy t ht).div (dv hl ht) hv.ne' using 1
  rw [show w t=W t^2 from (ws ht).symm,
      show n ℓ t=V ℓ t^2 from (vs hl ht).symm,C]
  field_simp
  ring

structure Orbit (p ℓ z : ℝ) (S F : ℝ → ℝ) : Prop extends Domain p ℓ where
  hz : 0<z
  ht : z<1
  ds : ∀ t : ℝ, |t|<1 → HasDerivAt S (t*S t/w t+F t/n ℓ t) t
  df : ∀ t : ℝ, |t|<1 → HasDerivAt F (p*S t/w t+ℓ*t*F t/n ℓ t) t
  nn : ∀ t∈Icc (-z) z, 0≤S t ∧ 0≤F t
  strict : ∀ t∈Ioc (-z) z, 0<S t ∧ 0<F t

theorem Frame.arc (L : Frame p ℓ) (hz : 0<z) (ht : z<1)
    (hx : 0≤x) (hy : 0≤y) (he : 0<x+y) :
    ∃ S F, Orbit p ℓ z S F ∧ S (-z)=x ∧ F (-z)=y ∧
      S z=L.diag z*x+L.top z*y ∧ F z=L.bot z*x+L.diag z*y := by
  have hi : |z|<1 := (abs_of_pos hz).trans_lt ht
  have hi' : |-z|<1 := by simpa using hi
  have hw := wp hi
  have hv := vp L.lt hi
  obtain ⟨X,Y,U,h1,h2,h3,h4⟩ := L.propagate hi x y
  let S (v : ℝ) := X v/W v
  let F (v : ℝ) := Y v/V ℓ v
  have ls : S (-z)=x := by simp [S,h1,w_even,hw.ne']
  have lf : F (-z)=y := by simp [F,h2,v_even,hv.ne']
  have strict (v) (h : v∈Ioc (-z) z) : 0<S v ∧ 0<F v := by
    have hu := inside hi' hi (Ioc_subset_Icc_self h)
    have h0 : 0<X (-z)+Y (-z) := by
      rw [h1,h2]
      rcases hx.eq_or_lt with e|e
      · have : 0<y := by linarith
        positivity
      positivity
    obtain ⟨s,f⟩ := L.pos U hi' hu (by rw [h1];positivity) (by rw [h2];positivity) h0 h.1
    exact ⟨div_pos s (wp hu),div_pos f (vp L.lt hu)⟩
  refine ⟨S,F,⟨L.toDomain,hz,ht,fun _ h => (U.unscale L.lt h).1,
    fun _ h => (U.unscale L.lt h).2,?_,strict⟩,ls,lf,by simp [S,h3,hw.ne'],by simp [F,h4,hv.ne']⟩
  rintro v ⟨h,h'⟩
  rcases h.eq_or_lt with rfl|h
  · rw [ls,lf];exact ⟨hx,hy⟩
  exact ⟨(strict v ⟨h,h'⟩).1.le,(strict v ⟨h,h'⟩).2.le⟩
end PL01.Family.PG.Transfer
