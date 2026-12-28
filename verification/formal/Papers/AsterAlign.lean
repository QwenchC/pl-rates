import Papers.AsterDuo
import Papers.AsterRight
import Papers.AsterImage
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}

def aligned (x y z s r : ℝ) (W : ℝ → Vec) (Ω : ℝ → ℝ) (Y : ℝ → Space) :=
  ∀ t∈Ioc s r,realize x y z (W t)=Ω t • Y t
def follows (x y z : ℝ) (P : Law a) (r : ℝ) (Y : ℝ → Space) :=
  ∀ t∈Icc (0:ℝ) 1,realize x y z (fun i => P.W i t)=(r*P.ω t) • Y (r*t)
lemma Roll.follows (F : Roll s r U W Ω) (ha : 0<a) {Y : ℝ → Space}
    (H : aligned x y z s r W Ω Y) : Pattern.follows x y z (F.law ha) r Y := by
  intro t ht
  rcases le_or_gt t (s/r) with h|h
  · have hg : ∀ i,(F.law ha).W i t=0 := fun i => (F.ramp i).empty h
    have he : (F.law ha).ω t=0 := speed_left Ω h
    rw [he,mul_zero,zero_smul]
    ext i
    fin_cases i <;> simp [realize,hg,Planar.point]
  have hh : t∈Ioc (s/r) 1 := ⟨h,ht.2⟩
  rw [show (fun i => (F.law ha).W i t)=W (r*t) from funext fun i => F.W_eq ha i hh,
    F.omega_eq ha hh,mul_div_cancel₀ _ F.pos.ne']
  exact H _ (clock_lt F.pos hh)
lemma Duo.align {I J : Lens} (M : Duo I J U) {Y : ℝ → Space}
    (h₀ : EqOn (image x y z I) Y (Ioc I.lo I.hi))
    (h₁ : EqOn (image x y z J) Y (Ioc J.lo J.hi)) :
    aligned x y z I.lo J.hi (chain I J) (combined I J) Y := by
  intro t ht
  rcases le_or_gt t I.hi with h|h
  · rw [chain,combined,glue_l _ _ h,glue_l _ _ h,M.first.mass_eq x y z ⟨ht.1.le,h⟩,
      h₀ ⟨ht.1,h⟩]
  have hu : J.lo< t := M.join ▸ h
  rw [chain,combined,glue_r M.joint h.le,glue_r M.thick h.le,
    M.last.mass_eq x y z ⟨hu.le,ht.2⟩,h₁ ⟨hu,ht.2⟩]

end PL01.Family.TwoQuery.Pattern
