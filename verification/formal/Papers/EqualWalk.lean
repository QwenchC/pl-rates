import Papers.StrongClock
/-! A center and the pair inequalities characterize the equality case. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.RealSigns.Charts
open Interp Interp.Billiard
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {a l h T u t s v : ℝ} {D : ι → Site E} {i j : ι} {x y : E}

def Ends (a : ℝ) (D : ι → Site E) :=
  (∀ i, 0≤(D i).rest) ∧ ∃ x : E, ∀ i,
    ‖(D i).y-x‖≤(D i).radius a ∧
    ∀ j, (D j).test (-a) x≤0 ∧ (D j).test (-a) (D i).y≤(D i).rest

lemma bow (W : Site E) (x y : E) (a t : ℝ) :
    W.test (-a) (x+t • (y-x))=(1-t)*W.test (-a) x+t*W.test (-a) y-
      a/2*‖y-x‖^2*t*(1-t) := by
  simp only [Site.test,inner_sub_right,inner_add_right,real_inner_smul_right,norm_sub_sq_real,
    norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inner_sub_left,
    inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [real_inner_comm y x]
  ring

lemma straight_go (ha : 0<a) (hr : 0≤(D i).rest)
    (hl : ‖(D i).y-x‖≤(D i).radius a)
    (hw : ∀ j, (D j).test (-a) x≤0 ∧ (D j).test (-a) (D i).y≤(D i).rest) :
    Go a a D i x := by
  let T := (D i).radius a
  let b := ‖(D i).y-x‖
  have hb : 0≤b := norm_nonneg _
  have ht : 0≤T := hb.trans hl
  have hh := Site.height (s:=D i) ha hr
  rcases ht.eq_or_lt with e|e
  · apply (go_zero e.symm).mpr
    exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hl.trans e.ge) hb))).symm,
      fun _ => (hw _).1⟩
  obtain ⟨q,h0,h1,hc⟩ := clock_exists hb hl
  refine ⟨fun t => x+q t • ((D i).y-x),by simp [h0],by simp [h1 e],?_,?_⟩
  · intro s hs t hu
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs]
    exact clock_travel (sub_nonneg.mpr ((sq_le_sq₀ hb ht).mpr hl)) hu.1 hs.1
      (hc t hu).1.1 (hc s hs).1.1 (hc t hu).2 (hc s hs).2
  intro j t hu
  obtain ⟨hqt,he⟩ := hc t hu
  rw [bow,← he,cost]
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqt.2) (hw j).1
  have h3 := mul_le_mul_of_nonneg_left (hw j).2 hqt.1
  linarith only [h2,h3,congrArg (fun x : ℝ => q t*x) hh]

theorem equality (ha : 0<a) : Free a a D ↔ Ends a D := by
  constructor
  · rintro ⟨hn,x,h⟩
    refine ⟨hn,x,?_⟩
    intro i
    obtain ⟨y,hy,H⟩ := h i
    have he := hy ha;subst y
    obtain ⟨G,h0,h1,hs,hg⟩ := H
    have hm := Site.radius_nn (D i) a
    have h2 := hs _ (left_mem_Icc.mpr hm) _ (right_mem_Icc.mpr hm)
    rw [h0,h1,sub_zero,abs_of_nonneg hm] at h2
    refine ⟨h2,fun j => ⟨?_,?_⟩⟩
    · simpa [h0] using hg j _ (left_mem_Icc.mpr hm)
    simpa only [h1,Site.height ha (hn i)] using hg j _ (right_mem_Icc.mpr hm)
  rintro ⟨hn,x,h⟩
  exact ⟨hn,x,fun i => ⟨x,fun _ => rfl,straight_go ha (hn i) (h i).1 (h i).2⟩⟩

end PL01.Family.RealSigns.Charts
