import Papers.SlateAnchor
import Papers.SlateSqrt
import Mathlib.Analysis.Complex.SqrtDeriv
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

structure Frame (A : Grid) where
  z : ℂ
  u : ℕ → ℂ
  t : ℂ
  real : Prop
  sm : A.Small
  dom : Domain A z u

/-- Validity along a holomorphic curve and consistency on the real slice. -/
def Link (L : Frame A) (X : Jet) (M : ℂ → ℂ) (x : ℝ) :=
  X.ok=true → Encloses A L.z L.u X (M L.t) ∧
    DifferentiableAt ℂ M L.t ∧ (L.real → M L.t=(x:ℂ))

variable {L₀ : Frame A} {M N : ℂ → ℂ} {f₀ g₀ : ℝ}
lemma Link.correct (H : Link L₀ X M f₀) : Correct A L₀.z L₀.u X (M L₀.t) :=
  fun h => (H h).1
lemma Link.add (H : Link L₀ X M f₀) (H' : Link L₀ Y N g₀) :
    Link L₀ (A.add X Y) (fun t => M t+N t) (f₀+g₀) := by
  intro he
  have h := he
  simp only [Grid.add,Bool.and_eq_true] at h
  obtain ⟨_,d,r⟩ := H h.1.1.1
  obtain ⟨_,d',r'⟩ := H' h.1.1.2
  exact ⟨H.correct.add H'.correct he,d.add d',fun f => by simp only [r f,r' f,ofReal_add]⟩
lemma Link.sub (H : Link L₀ X M f₀) (H' : Link L₀ Y N g₀) :
    Link L₀ (A.sub X Y) (fun t => M t-N t) (f₀-g₀) := by
  intro he
  have h := he
  simp only [Grid.sub,Bool.and_eq_true] at h
  obtain ⟨_,d,r⟩ := H h.1.1.1
  obtain ⟨_,d',r'⟩ := H' h.1.1.2
  exact ⟨H.correct.sub H'.correct he,d.sub d',fun f => by simp only [r f,r' f,ofReal_sub]⟩
lemma Link.mul (H : Link L₀ X M f₀) (H' : Link L₀ Y N g₀) :
    Link L₀ (A.mul X Y) (fun t => M t*N t) (f₀*g₀) := by
  intro he
  have h := he
  simp only [Grid.mul,Bool.and_eq_true] at h
  obtain ⟨_,d,r⟩ := H h.1.1.1
  obtain ⟨_,d',r'⟩ := H' h.1.1.2
  exact ⟨H.correct.mul L₀.sm L₀.dom H'.correct he,d.mul d',fun f => by simp only [r f,r' f,ofReal_mul]⟩
lemma Frame.nat (L : Frame A) (i : ℕ) : Link L (A.nat i) (fun _ => (i:ℂ)) (i:ℝ) :=
  fun h => ⟨L.sm.nat i h,differentiableAt_const _,fun _ => by simp⟩
lemma Frame.rat (L : Frame A) (i j : ℕ) :
    Link L (A.rat i j) (fun _ => (i:ℂ)/j) ((i:ℝ)/j) :=
  fun h => ⟨L.sm.rat i j h,differentiableAt_const _,fun _ => by simp⟩

end PL01.Family.TwoQuery.Slate
