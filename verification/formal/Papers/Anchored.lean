import Papers.FromLens
/-! Paper II, Theorem ip:anchored in the original data space. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}
open PairTest (sites sites_range)
open Arity (pin pin_rest)
variable {z : E} {x : Site E}

def Tests (a l : ℝ) (x : Site E) (z : E) :=
  0 ≤ x.rest ∧ a^2*(x.radius a)^2 ≤ ‖x.g‖^2 ∧ ‖x.y-z‖ ≤ x.radius a ∧
    Check a l (level a l x) (x.radius a) (offset l x z) x.g

variable [CompleteSpace E]
theorem anchored (hl : 0 < l) (ha : l < a) (x : Site E) (z : E) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) (l/(1+l)) {x,pin z}) ↔ Tests a l x z := by
  have ha' := hl.trans ha
  have hh := walks_iff ha' (neg_nonpos.mpr hl.le) (by linarith : 0 ≤ a+ -l) (sites x (pin z))
  rw [neg_neg,sub_neg_eq_add,sites_range] at hh
  have hr (hg : a^2*(x.radius a)^2 ≤ ‖x.g‖^2) (hd : ‖x.y-z‖ ≤ x.radius a) :=
    rule hl ha (x.radius_nn a) (show ‖x.g‖^2=level a l x+l*a*(x.radius a)^2 by
      unfold level;ring) hg (show ‖x.g-offset l x z‖ ≤ l*x.radius a by
        rw [← terminal_offset l x,gap hl]
        exact mul_le_mul_of_nonneg_left hd hl.le)
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨X,h⟩ := hh.mp ⟨F,hF⟩
    obtain ⟨hd,hf⟩ := forward ha' hl h
    have hx : 0 ≤ x.rest := h.nn false
    have hp := hF.2.1 x.x
    have he := hF.2.2.2 x (by simp)
    rw [he.1,he.2] at hp
    field_simp at hp
    have h0 := Site.height ha' hx
    unfold Site.rest at h0
    have hg : a^2*(x.radius a)^2 ≤ ‖x.g‖^2 :=
      by linarith only [hp,congrArg (fun y => a*y) h0]
    exact ⟨hx,hg,hd,(hr hg hd).mp hf⟩
  rintro ⟨hx,hg,hd,hc⟩
  exact hh.mpr (backward ha' hl ha.le hx ((hr hg hd).mpr hc))

theorem normalized {ℓ p : ℝ} (hl : 0 < ℓ) (hp : ℓ < p) (hp' : p < 1) (x : Site E) (z : E) :
    (∃ F : Smooth E, Realizes F p ℓ {x,pin z}) ↔ Tests (p/(1-p)) (ℓ/(1-ℓ)) x z := by
  have h1 := sub_pos.mpr hp'
  have h2 := sub_pos.mpr (hp.trans hp')
  have h := anchored (div_pos hl h2)
    (show ℓ/(1-ℓ) < p/(1-p) by rw [div_lt_div_iff₀ h2 h1];linarith) x z
  rwa [show p/(1-p)/(1+p/(1-p))=p by field_simp;ring,
    show ℓ/(1-ℓ)/(1+ℓ/(1-ℓ))=ℓ by field_simp;ring] at h

end Interp.Anchor
end PL01.Family
