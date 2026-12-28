import Family.XStrong
/-! Transport sharp amplitudes by a common displacement in the unit ball. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
omit [CompleteSpace E] in
lemma move_iff (g : E → E) (he : 0≤e) :
    Step g h e x y ↔ ∃ u, ‖u‖≤‖g x‖ ∧ y=x-h • g x+(|h| *e) • u := by
  have ht := mul_nonneg (abs_nonneg h) he
  constructor
  · intro H
    rcases ht.eq_or_lt with ha|ha
    · rw [Step,← ha,zero_mul,norm_le_zero_iff,sub_eq_zero] at H
      exact ⟨0,by simp,by simp [H]⟩
    refine ⟨(|h| *e)⁻¹ • (y-(x-h • g x)),?_,?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
      exact H
    rw [smul_inv_smul₀ ha.ne',add_sub_cancel]
  · rintro ⟨u,hu,rfl⟩
    rw [Step,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hu ht

def travel (h e k t : ℝ) := |h-k|+|(|h| *e)-(|k| *t)|

lemma travel_nn (h e k t : ℝ) : 0≤travel h e k t :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

omit [CompleteSpace E] in
lemma move (g : E → E) (he : 0≤e) (ht : 0≤t) (H : Step g h e x y) :
    ∃ q, Step g k t x q ∧ ‖y-q‖ ≤ travel h e k t * ‖g x‖ := by
  obtain ⟨u,hu,rfl⟩ := (move_iff g he).mp H
  refine ⟨x-k • g x+(|k| *t) • u,(move_iff g ht).mpr ⟨u,hu,rfl⟩,?_⟩
  rw [show x-h • g x+(|h| *e) • u-(x-k • g x+(|k| *t) • u)=
    (k-h) • g x+(|h| *e-|k| *t) • u by module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,travel,add_mul,abs_sub_comm k h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (abs_nonneg _))

lemma grad_cap (hn : ∀ u, 0≤F.f u) (x : E) : ‖F.g x‖ ≤ √(2*F.f x) :=
  Real.le_sqrt_of_sq_le (F.descent hn x)

lemma root_lip (hn : ∀ u, 0≤F.f u) (x y : E) :
    √(2*F.f y)≤√(2*F.f x)+‖y-x‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h1 := (le_abs_self _).trans (F.quadratic x (y-x))
  rw [add_sub_cancel] at h1
  have h2 := (real_inner_le_norm (F.g x) (y-x)).trans
    (mul_le_mul_of_nonneg_right (grad_cap hn x) (norm_nonneg _))
  rw [add_sq,sq_sqrt (mul_nonneg zero_le_two (hn x))]
  linarith only [h1,h2]

def amplitude (p ℓ h e : ℝ) := √(factorSq p ℓ h e)

lemma sq_amplitude (H : Valid p ℓ) (he : 0≤e) (h : ℝ) :
    amplitude p ℓ h e ^ 2 = factorSq p ℓ h e := by
  apply Real.sq_sqrt
  obtain ⟨F,u,_,_,hn,_,hx,hv⟩ := (sharp (E:=Plane) H he h).2
  exact nonneg_of_mul_nonneg_left (by rw [← (hv 0).2];exact hn _) hx

lemma amplitude_nn (p ℓ h e : ℝ) : 0 ≤ amplitude p ℓ h e := sqrt_nonneg _

theorem amplitude_transfer (H : Valid p ℓ) (he : 0≤e) (ht : 0≤t) :
    amplitude p ℓ h e ≤ amplitude p ℓ k t + travel h e k t := by
  obtain ⟨F,u,pl,hg,hn,_,hx,hv⟩ := (sharp (E:=Plane) H he h).2
  obtain ⟨y,hy,hd⟩ := move (k:=k) F.g he ht (hv 0).1
  have hh := (sharp H ht k).1 F pl hg hn _ _ hy
  have hy' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh zero_le_two)
  have h1 := root_lip hn y (u (0+1))
  have h2 := hd.trans (mul_le_mul_of_nonneg_left (grad_cap hn _) (travel_nn _ _ _ _))
  have h3 : 0<2*F.f (u 0) := by positivity
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr h3)
  have h4 := h1.trans (add_le_add hy' h2)
  rw [(hv 0).2,mul_left_comm (2:ℝ) (factorSq _ _ _ _),
    mul_left_comm (2:ℝ) (factorSq _ _ _ _),
    Real.sqrt_mul' _ h3.le,Real.sqrt_mul' _ h3.le] at h4
  rw [add_mul]
  exact h4

theorem amplitude_lip (H : Valid p ℓ) (he : 0≤e) (ht : 0≤t) :
    |amplitude p ℓ h e-amplitude p ℓ k t| ≤ travel h e k t := by
  have h1 := amplitude_transfer (h:=h) (k:=k) H he ht
  have h2 := amplitude_transfer (k:=h) (h:=k) H ht he
  rw [show travel k t h e=travel h e k t by
    rw [travel,travel,abs_sub_comm k h,abs_sub_comm (|k| *t)]] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

end Relative
end PL01.Family
