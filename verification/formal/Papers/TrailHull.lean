import Family.DPlane
import Family.RTrail
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

variable {K : Set (E × ℝ)}

structure Solution (K : Set (E × ℝ)) (F : Smooth E) : Prop where
  hit : ∀ {y : E} {h : ℝ}, (y,h) ∈ K → ∀ x, Support K 0 (y,h) (x-y) →
    F.f x=h+‖x-y‖^2/2 ∧ F.g x=x-y
  guard : ∀ (u : E) (b : ℝ), (∀ v ∈ K, b-⟪u,v.1⟫ ≤ v.2) →
    ∀ x, b-‖u‖^2/2-⟪u,x⟫ ≤ F.f x

lemma realize (ha : 0<a) (zero : (z,0) ∈ K) (nn : ∀ u ∈ K, 0 ≤ u.2)
    (st : ∀ u ∈ K, ∀ n : ℕ, ∃ v ∈ K, Next a 0 (time n) u v) :
    ∃ F : Smooth E, Model a F ∧ Solution K F := by
  let S : Set (Site E) := {⟨z,0,0⟩}
  have hs : S.Nonempty := singleton_nonempty _
  have h : Sprouts a 0 S K z := by
    refine ⟨?_,?_,?_,st⟩
    · rintro x (rfl : x=⟨z,0,0⟩)
      simpa [Site.lift,Site.y,Site.rest] using zero
    · intro u hu
      simpa [energy] using nn u hu
    · rintro x (rfl : x=⟨z,0,0⟩) u hu
      simpa [Site.lift,Site.y,Site.rest] using nn u hu
  have hc := h.complete ha le_rfl (by linarith)
  let M := hc.model hs (by norm_num)
  have hr : Realizes (smooth M) (a/(1+a)) (-(0:ℝ)/(1-0)) S :=
    hc.realizes hs (by norm_num) ha
  norm_num at hr
  refine ⟨smooth M,⟨hr.1,hr.2.1,hr.2.2.1⟩,⟨?_,?_⟩⟩
  · intro y b hy x hx
    have hy' : (y,b) ∈ M.S := subset_closure (show MidGen K (y,b) from .base hy)
    have hx' : Support M.S M.m (y,b) (x-y) :=
      Radial.close_support (MidGen.contact hx)
    have hq := M.hit x hy' hx'
    refine ⟨?_,hq.1⟩
    change M.value x=_
    rw [hq.2]
    simp [cost,energy,show M.m=0 from rfl]
  · intro u b hb x
    have hh : Support K 0 (0,b) (-u) := by
      intro y hy
      simpa [sub_eq_add_neg] using hb y hy
    have hw := Radial.close_support (MidGen.contact hh) _ (M.mem x)
    simp only [zero_smul,add_zero,sub_zero,inner_neg_left] at hw
    change _ ≤ (M.pt x).2-(0:ℝ)/2*‖(M.pt x).1‖^2+‖x-(M.pt x).1‖^2/2
    have ht := sq_nonneg ‖u+(x-(M.pt x).1)‖
    rw [norm_add_sq_real,inner_sub_right] at ht
    linarith only [hw,ht]

end Coin.Trails
end PL01.Family
