import Papers.Horizontal
/-! Paper IV. A forbidden peak of the horizontally minimized value. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

open Metric
variable {S : Set R2} {d n g : R2} {m : ℝ}

variable {F : R2 → ℝ} {Y : R2 → Set R2}

namespace Landscape
variable (L : Landscape F Y ℓ p)
include L


lemma mixture_at (P : R2) (hP : ∀ x, F P ≤ F (atY x (P 1))) :
    ∃ g ∈ Y P, ∃ d ∈ Y P, ∃ s ∈ Icc (0:ℝ) 1,
      mix g d s 0=0 ∧ Support F ℓ P (mix g d s) := by
  obtain ⟨g,hg,d,hd,h1,h2⟩ := L.horizontal P hP
  obtain ⟨s,hs,he⟩ := zero_cross h1 h2
  refine ⟨g,hg,d,hd,s,hs,he,?_⟩
  intro Q
  have ha := hs.1
  have hb := hs.2
  rw [mix,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linear_combination (1-s)*(L.support P g hg Q)+s*(L.support P d hd Q)

lemma no_hill {t : ℝ} (hm : IsLocalMax (floor F) t) (ht : 0<floor F t) : False := by
  obtain ⟨x,hx,hP⟩ := L.bottom_at t
  let P := atY x t
  have hf : 0<F P := hx.symm ▸ ht
  have hn : P≠0 := by intro h; rw [h] at hf; exact (not_lt.mpr L.at0) hf
  obtain ⟨g,hg,d,hd,s,hs,h0,h⟩ := L.mixture_at P hP
  let w := mix g d s
  have hu : IsLocalMax (fun u => F P + (u-t)*w 1 + ℓ/2*(u-t)^2) t := by
    filter_upwards [hm] with u h'
    obtain ⟨y,hy,_⟩ := L.bottom_at u
    have he := h (atY y u)
    rw [dot,Motion.quad,h0] at he
    change F P+((y-x)*0+(u-t)*w 1)+((y-x)^2+ℓ*(u-t)^2)/2 ≤ F (atY y u) at he
    change floor F u ≤ floor F t at h'
    have hh : F P=floor F t := hx
    change F P+(u-t)*w 1+ℓ/2*(u-t)^2 ≤ F P+(t-t)*w 1+ℓ/2*(t-t)^2
    linarith only [he,hy,h',hh,sq_nonneg (y-x)]
  have hh := (hasDerivAt_id' t).sub_const t
  have he := hu.hasDerivAt_eq_zero
    (((hh.mul_const (w 1)).const_add (F P)).add ((hh.pow 2).const_mul (ℓ/2)))
  have hz : w 1=0 := by simpa using he
  have hl : 2*p*F P ≤ ‖w‖^2 := L.pair P hn g hg d hd s hs
  have hw : w 0=0 := h0
  rw [norm2,hw,hz] at hl
  have hp := L.hp
  nlinarith

lemma raise (P : R2) (hr : 0<r) (hh : ∀ d,r*‖d‖ ≤ peak (Y P) d) (t : ℝ) :
    F P + r*|t-P 1| + ℓ/2*(t-P 1)^2 ≤ floor F t := by
  obtain ⟨x,hx,_⟩ := L.bottom_at t
  let Q := atY x t
  obtain ⟨g,hg,he⟩ := reaches (L.compact P) (L.nonempty P) (Q-P)
  have h1 := L.support P g hg Q
  rw [he,Motion.quad] at h1
  have h2 : |t-P 1| ≤ ‖Q-P‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,norm2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h3 : (Q-P) 1=t-P 1 := rfl
  have h4 : F Q=floor F t := hx
  rw [h3] at h1
  linarith only [h1,h4,hh (Q-P),mul_le_mul_of_nonneg_left h2 hr.le,sq_nonneg ((Q-P) 0)]

end Landscape

end PL01.Family.PG.Fan
