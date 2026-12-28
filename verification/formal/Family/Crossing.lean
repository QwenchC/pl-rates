import Family.PerspectiveStep
/-! The gap is present for every nonendpoint PL class at the scalar crossing. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The two scalar endpoint contractions coincide at this inverse stepsize. -/
structure Crossing (p ℓ β : ℝ) : Prop where
  hp : 0 < p
  hp' : p < 1
  hl : -1 ≤ ℓ
  hlp : ℓ < p
  hlb : ℓ < β
  hb : 1/2 < β
  hb' : β < 1
  he : p*(1-β)=(β-ℓ)*(2*β-1)

variable {p ℓ β : ℝ}

theorem crossing_exists (hp : 0 < p) (hp' : p < 1) (hl : -1 ≤ ℓ) (hlp : ℓ < p) :
    ∃ β, Crossing p ℓ β := by
  let g := fun s : ℝ => p*(1-s)-(s-ℓ)*(2*s-1)
  have h0 : max (1/2 : ℝ) ℓ < 1 := max_lt (by norm_num) (hlp.trans hp')
  have h1 : 0 < g (max (1/2) ℓ) := by
    have h : 0 < p*(1-max (1/2) ℓ) := mul_pos hp (sub_pos.mpr h0)
    unfold g
    rcases le_total (1/2) ℓ with hh|hh
    · rw [max_eq_right hh,sub_self,zero_mul,sub_zero]
      rwa [max_eq_right hh] at h
    · rw [max_eq_left hh]
      linarith only [hp]
  have h2 : g 1 < 0 := by unfold g;linarith
  have hc : Continuous g := by unfold g;fun_prop
  obtain ⟨β,hβ,he⟩ := intermediate_value_Icc' h0.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (g 1) (g (max (1/2) ℓ)) from ⟨h2.le,h1.le⟩)
  have hx := hβ.1.lt_of_ne (by intro h;rw [h,he] at h1; exact lt_irrefl _ h1)
  have hy := hβ.2.lt_of_ne (by intro h; rw [h] at he;exact h2.ne he)
  exact ⟨β,hp,hp',hl,hlp,(max_lt_iff.mp hx).2,(max_lt_iff.mp hx).1,hy,sub_eq_zero.mp he⟩

theorem Crossing.unique (H : Crossing p ℓ β) {s : ℝ} (J : Crossing p ℓ s) : β = s := by
  have hh : 0 < p+2*(β-ℓ)+(2*s-1) := by linarith [H.hp,H.hlb,J.hb]
  have he : (p+2*(β-ℓ)+(2*s-1))*(s-β)=0 := by linarith only [H.he,J.he]
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hh.ne')).symm

theorem Crossing.realize (H : Crossing p ℓ β) :
    ∃ K : Tilt, K.p=p ∧ K.l=ℓ ∧ K.w=β := by
  let c := p-ℓ
  let C (t : ℝ) := c*(1+β*t/2)
  let L (t : ℝ) := (1+2*(β-ℓ)+p)^2*(C t)^2*t
  let R := 4*(1-p)*(β-ℓ)*c*β
  have hpc : 0 < c := sub_pos.mpr H.hlp
  have hp1 := sub_pos.mpr H.hp'
  have hbl := sub_pos.mpr H.hlb
  have hb : 0 < β := by linarith [H.hb]
  have hR : 0 < R := by unfold R;positivity
  have hL : Continuous L := by unfold L C;fun_prop
  have lim : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have hh := hL.continuousWithinAt (x := 0) (s := Ioi 0)
    change Tendsto L _ (𝓝 (L 0)) at hh
    simpa only [show L 0=0 by unfold L;ring] using hh
  obtain ⟨t,hlt,ht,ht1⟩ := ((lim.eventually (gt_mem_nhds hR)).and
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one' ℝ))))).exists
  change 0 < t at ht
  change t < 1 at ht1
  have hct : 0 < c*β*t := by positivity
  have hsmall := mul_le_mul_of_nonneg_right (show L t < R from hlt).le ht.le
  have h : c = p-ℓ := rfl
  refine ⟨⟨p,ℓ,β,C t,t,H.hp,H.hp',H.hl,H.hlp,hb,H.hb',H.hlb,?_,ht,ht1,?_,?_⟩,rfl,rfl,rfl⟩
  · unfold C
    linarith only [hct,h]
  · unfold L R C at *
    rw [← h]
    linarith only [hsmall]
  · unfold C
    rw [← h]
    linarith only [hct]

theorem Crossing.ratio (H : Crossing p ℓ β) :
    (β-ℓ)/(β-ℓ+p) = (1-β)/β := by
  have hβ : 0 < β := by linarith [H.hb]
  rw [div_eq_div_iff (by linarith [H.hp,H.hlb] : β-ℓ+p ≠ 0) hβ.ne']
  linarith only [H.he]

theorem Crossing.gap (H : Crossing p ℓ β) :
    ∃ (A : Split R2) (x y : R2),
      A.Data p ℓ ∧ (∃ o ∈ A.D, A.F o = 0) ∧ A.Update β x y ∧ 0 < A.F x ∧
      max (((1-β)/β)^2) (((β-ℓ)/(β-ℓ+p))^2) < A.F y / A.F x := by
  obtain ⟨K,rfl,rfl,rfl⟩ := H.realize
  refine ⟨K.prob,K.start,K.finish,K.data,⟨_,K.min_zero⟩,K.update,K.positive,?_⟩
  rw [H.ratio,max_self,lt_div_iff₀ K.positive]
  apply K.strict
  · rw [div_mul_cancel₀ _ K.hw.ne']
  · rw [← H.ratio]
    exact (div_mul_cancel₀ K.b (add_pos K.bp K.hp).ne').symm

theorem family_gap (hp : 0 < p) (hp' : p < 1) (hl : -1 ≤ ℓ) (hlp : ℓ < p) :
    ∃ β, Crossing p ℓ β ∧ ∃ (A : Split R2) (x y : R2),
      A.Data p ℓ ∧ (∃ o ∈ A.D, A.F o = 0) ∧ A.Update β x y ∧ 0 < A.F x ∧
      max (((1-β)/β)^2) (((β-ℓ)/(β-ℓ+p))^2) < A.F y / A.F x := by
  obtain ⟨β,H⟩ := crossing_exists hp hp' hl hlp
  exact ⟨β,H,H.gap⟩

end PL01.Family.PG
