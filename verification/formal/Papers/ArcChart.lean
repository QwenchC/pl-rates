import Papers.RestrictedRing
import Papers.VectorQuantifier
import Papers.SectorClipping
/-! Uniform description of the two spinning directions, in the appropriate ordered-ring language. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
open scoped RealInnerProductSpace
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {X Y W : α → E}
open Interp Interp.Billiard
namespace Charts
variable {a l d s t w r : α → ℝ}
variable {P : α → Arena E ι}

def Allowed (L : Logic) (a l : α → ℝ) : Prop :=
  L=trig ∨ (∀ z, l z≠0) ∧ ∃ K, Sector.RationalScale K ∧ ∀ z, Anchor.gain (a z) (l z)=K

lemma Allowed.comp (h : Allowed L a l) (j : β → α) : Allowed L (fun z => a (j z)) (fun z => l (j z)) := by
  rcases h with e|⟨he,K,hk,u⟩
  · exact .inl e
  exact .inr ⟨fun _ => he _,K,hk,fun _ => u _⟩

structure Dial (L : Logic) (R : Subring (α → ℝ)) (a l : α → ℝ) : Prop where
  base : Scalar L R a
  bend : Scalar L R l
  hl : ∀ z, 0≤l z
  ha : ∀ z, l z<a z
  ok : Allowed L a l

namespace Dial
variable (H : Dial L R a l)
include H

lemma comp (e : Over R S j) : Dial L S (fun z => a (j z)) (fun z => l (j z)) :=
  ⟨H.base.comp e,H.bend.comp e,fun _ => H.hl _,fun _ => H.ha _,H.ok.comp j⟩

lemma gain : Scalar L R (fun z => Anchor.gain (a z) (l z)) :=
  ((H.base.sub H.bend).div H.base).sqrt
lemma upper (z : α) : Anchor.gain (a z) (l z)≤1 := by
  have ha := (H.hl z).trans_lt (H.ha z)
  exact Real.sqrt_le_one.mpr ((div_le_one ha).mpr (sub_le_self _ (H.hl z)))

lemma turns [Full R] (h : Scalar L R f) :
    Scalar L R (fun z => sin (Anchor.gain (a z) (l z)*arcsin (f z))) ∧
    Scalar L R (fun z => cos (Anchor.gain (a z) (l z)*arcsin (f z))) := by
  rcases H.ok with rfl|⟨_,K,hk,he⟩
  · have ht := H.gain.mul (arcsin_chart h)
    have he (z : α) : Anchor.gain (a z) (l z)*arcsin (f z) ∈ Icc (-(π/2)) (π/2) := by
      have hn : 0≤Anchor.gain (a z) (l z) := sqrt_nonneg _
      have hu := mul_le_of_le_one_left (by positivity : 0≤π/2) (H.upper z)
      exact ⟨by linarith [mul_le_mul_of_nonneg_left (neg_pi_div_two_le_arcsin (f z)) hn],
        (mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two _) hn).trans hu⟩
    have hh := sine_chart ht he
    exact ⟨hh,(Scalar.one.sub (hh.pow 2)).sqrt.congr fun _ => by
      rw [← cos_sq',Real.sqrt_sq (cos_nonneg_of_mem_Icc (he _))]⟩
  by_cases hb : Nonempty α
  · obtain ⟨u⟩ := hb
    have hu := H.upper u
    rw [he u] at hu
    simp only [he]
    exact ⟨Sector.scale_sin hk hu h,Sector.scale_cos hk hu h⟩
  exact ⟨(Scalar.zero (L:=L) (R:=R)).congr (fun z => (hb ⟨z⟩).elim),
    (Scalar.zero (L:=L) (R:=R)).congr (fun z => (hb ⟨z⟩).elim)⟩
end Dial

end Charts

end PL01.Family.RealSigns
