import Family.YLine
/-! Two eigendirections with noise-dependent initial weights and an exact reading. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {V : E} {Q : ℝ}

lemma make_wall (hg : Admissible G p ℓ) (hx : 0<G.f x)
    (hr : ‖V-G.g x‖=e*‖G.g x‖) (hs : ‖V‖^2=(1-e^2)*‖G.g x‖^2)
    (hv : G.f (x-h • V)=Q*G.f x) (ho : ⟪G.g (x-h • V),V⟫=0)
    (hl : Strong G p) : ∃ η, Wall G p ℓ e h Q η x V := by
  let η := ‖G.g x‖^2/(2*G.f x)
  have hy : ‖G.g x‖^2=2*η*G.f x := by unfold η;field_simp
  refine ⟨η,hg,hx,hr,hs,hy,hv,ho,hl _,?_⟩
  intro t
  have h0 := hl (x-h • V) (x-t • V)
  rw [show x-t • V-(x-h • V)=(h-t) • V by module,real_inner_smul_right,ho,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hs,hy,hv] at h0
  linarith only [h0]

open _root_.PL01.Family.Balanced

lemma sc_components (H : Valid p ℓ) (he : 0≤e) (he' : e<1) :
    1-scStep p e*(1+e)= -bench p (scStep p e) e ∧
    1-scStep p e*(1-e)*p=bench p (scStep p e) e := by
  have ht := mul_pos H.hp (sub_pos.mpr he')
  have hs : 0<1+e+p*(1-e) := by positivity
  have hx : scStep p e*(1+e+p*(1-e))=2 := div_mul_cancel₀ _ hs.ne'
  have hz : left p (scStep p e) e=right (scStep p e) e := by
    unfold left right;linarith only [hx]
  rw [bench,max_eq_right hz.le]
  constructor
  · unfold right;ring
  exact hz

lemma sc_displacement (H : Valid p ℓ) (he : 0≤e) (he' : e<1) (a b : ℝ) :
    pt a (b/p)-scStep p e • pt ((1+e)*a) ((1-e)*b)=
    pt (-(bench p (scStep p e) e)*a) (bench p (scStep p e) e*(b/p)) := by
  obtain ⟨h1,h2⟩ := sc_components H he he'
  rw [← h1,← h2]
  have hp := H.hp
  unfold pt
  match_scalars
  · ring
  field_simp

lemma sc_directions (H : Valid p ℓ) (he : 0≤e) (ha : a^2=1-e) (hb : b^2=1+e) :
    let G := solution H.hp H.hp'
    let V := pt ((1+e)*a) ((1-e)*b)
    let x := pt a (b/p)
    ‖V-G.g x‖=e*‖G.g x‖ ∧ ‖V‖^2=(1-e^2)*‖G.g x‖^2 := by
  dsimp only
  rw [grad,mul_div_cancel₀ _ H.hp.ne']
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
    rw [show pt ((1+e)*a) ((1-e)*b)-pt a b=pt (e*a) (-e*b) by unfold pt;module,
      mul_pow,pt,pt,axes_sq axes.en axes.un axes.eu,axes_sq axes.en axes.un axes.eu]
    ring
  rw [pt,pt,axes_sq axes.en axes.un axes.eu,axes_sq axes.en axes.un axes.eu,mul_pow,mul_pow,ha,hb]
  ring

end Relative
end PL01.Family
