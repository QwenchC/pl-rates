import Family.Endpoints
import PL01.Line
/-! One-dimensional sharpness for every valid lower curvature, including p = 1. -/
open Set Real Filter
open scoped RealInnerProductSpace
noncomputable section
namespace PL01.Family
variable {p ℓ h : ℝ}
theorem line_family (H : Valid p ℓ) (hh : 0 < h) :
    (∀ F : Smooth ℝ, PL F p → Strong F ℓ → (∀ u, 0 ≤ F.f u) → ∀ x : ℝ, ∀ n : ℕ,
      F.f ((step F h)^[n] x) ≤ scRate p h ^ n * F.f x) ∧
    (∃ (F : Smooth ℝ) (x : ℝ), PL F p ∧ Strong F ℓ ∧ (∀ u, 0 ≤ F.f u) ∧ (∃ u, F.f u = 0) ∧
      0 < F.f x ∧ ∀ n : ℕ, F.f ((step F h)^[n] x) = scRate p h ^ n * F.f x) := by
  have hp := H.hp
  have hp' := H.hp'
  constructor
  · intro F pl _ hn
    exact iterate_bound (sq_nonneg _) (line_step hp pl hn hh)
  have ex : ∃ s : ℝ, p ≤ s ∧ s ≤ 1 ∧ scRate p h = (1-h*s)^2 := by
    unfold scRate
    rcases le_total (h-1) (1-p*h) with he|he
    · exact ⟨p,le_rfl,hp',by rw [max_eq_left he,mul_comm p h]⟩
    · exact ⟨1,hp',le_rfl,by rw [max_eq_right he];ring⟩
  obtain ⟨s,hps,hs',he⟩ := ex
  have hs := hp.trans_le hps
  let Q := quad ℝ hs.le hs'
  refine ⟨Q,1,quad_pl _ _ hps,strong_quad _ _ (H.hl'.trans hps),?_,⟨0,?_⟩,?_,?_⟩
  · intro u
    change 0 ≤ s/2*‖u‖^2
    positivity
  · change s/2*‖(0:ℝ)‖^2 = 0
    simp
  · change 0 < s/2*‖(1:ℝ)‖^2
    simpa using hs
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ht (y : ℝ) : Q.f (step Q h y) = scRate p h * Q.f y := by
        rw [he]
        exact quad_step hs.le hs' y h
      rw [Function.iterate_succ_apply',ht,ih,pow_succ',mul_assoc]

end PL01.Family
