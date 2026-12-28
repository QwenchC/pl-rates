import Family.Retention
/-! The upper quadratics use a common inverse flow at all times. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}
structure AllCap (F : Smooth E) (x : E) (κ : Param) (w S ε η : ℝ) extends Walk (F.g x) κ w S ε where
  cone : ∀ s ∈ Icc (0:ℝ) S, ∀ u, (2*F.f u - (w-κ.a*s)^2/κ.a - η*‖F.g x‖^2)*(1-η) ≤
    ‖u-(x-F.g x+Y s+η • F.g x)‖^2

theorem full_cones
    (hf : Strong F κ.lower) (hS : 0 < S) (hs : κ.a*S < w)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2)
    (pl : PL F (κ.a/(1+κ.a))) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ Nonempty (AllCap F x κ w S ε η) := by
  have ha := κ.ha
  have hm : w^2 ≤ ‖F.g x‖^2 := by
    have h := pl x
    field_simp at h
    linarith
  let η := ε/(1+2*κ.m^2)
  have hη : 0 < η := by unfold η; positivity
  have hbnd : η*(1+2*κ.m^2)=ε := div_mul_cancel₀ _ (by positivity)
  have hsmall : η ≤ ε := by linarith only [hbnd,mul_nonneg hη.le (sq_nonneg κ.m)]
  have hη' := hsmall.trans_lt he'
  let r := 1-η
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  obtain ⟨J⟩ := Inverse.exists_inv F hr hr'
  let u := x-r • F.g x
  have hu : J.f u = F.f x-r/2*‖F.g x‖^2 := J.val_at x
  have hv : J.g u = F.g x := by unfold Inverse.g u; rw [J.right]
  have level (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) (v : E)
      (hc : J.f u-w*t+κ.a/2*t^2 < J.f v) : w-κ.a*t < ‖J.g v‖ := by
    have pp : 2*(κ.a/(1+κ.a))*F.f (J.P v) ≤ ‖J.g v‖^2 := pl _
    have eqn : 2*κ.a*J.f v ≤ (1+κ.a*η)*‖J.g v‖^2 := by
      field_simp at pp
      unfold Inverse.f
      unfold r at *
      linarith only [pp]
    have ew : 2*κ.a*J.f u = w^2 + κ.a*η*‖F.g x‖^2 := by
      rw [hu]
      unfold r
      linarith only [hval]
    have hw : 0 < w-κ.a*t := by nlinarith [ht.2]
    by_contra! hn
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 := (pow_le_pow_left₀ hw.le (show w-κ.a*t ≤ w by nlinarith [ht.1]) 2).trans hm
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_pos ha hη).le
    linarith only [eqn,ew,h1,h3,mul_lt_mul_of_pos_left hc ha]
  obtain ⟨Y,V,h0,hD,hcost⟩ := clipped_descent u J.grad (by positivity) J.lip ha hS hs level
  have hder := fun t ht => (hD t ht).1
  have hspeed := fun t ht => (hD t ht).2
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) : ‖Y t‖ ≤ t := by
    have h := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
       hder hspeed (left_mem_Icc.mpr hS.le) ht
    simpa [h0,Real.norm_eq_abs,abs_of_nonneg ht.1] using h
  have ho (t : ℝ) (ht : t ∈ Icc (0:ℝ) S) :
      2*⟪F.g x,Y t⟫ - κ.m*‖Y t‖^2 ≤ -2*w*t+κ.a*t^2+ε*t^2 := by
    have h := (inv_lower hf J u (Y t)).trans (hcost t ht)
    rw [hv] at h
    have hc : κ.m^2*(1-r)/r ≤ ε := by
      have hfr : 1-r=η := by unfold r;ring
      rw [hfr]
      refine le_trans ?_ (show 2*κ.m^2*η ≤ ε by linarith only [hbnd,hη])
      rw [div_le_iff₀ hr]
      have ht' : 0 ≤ 2*r-1 := by unfold r; linarith
      linarith only [mul_nonneg (mul_nonneg (sq_nonneg κ.m) hη.le) ht']
    linarith only [h,mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Y t‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2) he.le]
  refine ⟨η,hη,hsmall,⟨⟨⟨Y,V,h0,hder,hspeed,ho⟩,?_⟩⟩⟩
  intro S ht y
  have hx := J.upper (u+Y S) y
  have hc := hcost S ht
  rw [hu] at hc
  have hshift : 2*J.f (u+Y S) ≤ (w-κ.a*S)^2/κ.a + η*‖F.g x‖^2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ha]
    unfold r at hc
    linarith only [hval,mul_le_mul_of_nonneg_right hc ha.le]
  have eq : x-F.g x+Y S+η • F.g x=u+Y S := by unfold u r;module
  change (2*F.f y - (w-κ.a*S)^2/κ.a - η*‖F.g x‖^2)*r ≤ ‖y-(x-F.g x+Y S+η • F.g x)‖^2
  rw [eq]
  field_simp at hx
  linarith only [hx,mul_le_mul_of_nonneg_right hshift hr.le]


def AllCap.atTime {s : ℝ} (Y : AllCap F x κ w S ε η) (hs : s ∈ Icc (0:ℝ) S) :
    Cap F x κ w s ε η where
  Y := Y.Y
  V := Y.V
  init := Y.init
  der _ ht := (Y.der _ ⟨ht.1,ht.2.trans hs.2⟩).mono (Icc_subset_Icc le_rfl hs.2)
  speed _ ht := Y.speed _ ⟨ht.1,ht.2.trans hs.2⟩
  obs _ ht := Y.obs _ ⟨ht.1,ht.2.trans hs.2⟩
  cone := Y.cone s hs

omit [CompleteSpace E] in
lemma near_le {X Z K L : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1/2 → X ≤ (Z+√(ε*K))^2+ε*L) :
    X ≤ Z^2 := by
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht : Tendsto (fun ε : ℝ => (Z+√(ε*K))^2+ε*L) (𝓝[>] 0) (𝓝 (Z^2)) := by
    simpa using ((((hi.mul_const K).sqrt.const_add Z).pow 2).add (hi.mul_const L))
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/2)] with t ht
  exact h t ht.1 ht.2

end PL01.Family
