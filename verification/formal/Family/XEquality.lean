import Family.XModel
/-! Planar sharp paths with the same quotient for squared gradient norms. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

def EqualPath (p ℓ h r : ℝ) :=
  ∃ (G : Smooth Plane) (v : ℕ → Plane),
    PL G p ∧ Strong G ℓ ∧ (∀ u, 0 ≤ G.f u) ∧ (∃ u, G.f u=0) ∧ 0 < G.f (v 0) ∧
    ∀ i, v (i+1)=step G h (v i) ∧ G.f (v (i+1))=r*G.f (v i) ∧
       ‖G.g (v (i+1))‖^2=r*‖G.g (v i)‖^2

lemma quad_path (H : Valid p ℓ) (hs : p ≤ s) (ht : s ≤ 1) (h : ℝ) :
    EqualPath p ℓ h ((1-h*s)^2) := by
  have h0 := H.hp.trans_le hs
  let F := quad Plane h0.le ht
  let v := fun n : ℕ => (step F h)^[n] axes.e
  refine ⟨F,v,quad_pl _ _ hs,strong_quad _ _ (H.hl'.trans hs),?_,?_,?_,?_⟩
  · intro u
    change 0 ≤ s/2*‖u‖^2; positivity
  · exact ⟨0,by change s/2*‖(0:Plane)‖^2 = 0;simp⟩
  · change 0 < s/2*‖axes.e‖^2
    rw [axes.en];positivity
  · have he (x : Plane) : ‖F.g x‖^2=2*s*F.f x := by
      change ‖s • x‖^2 = 2*s*(s/2*‖x‖^2)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos h0];ring
    intro i
    have hv : v (i+1)=step F h (v i) := Function.iterate_succ_apply' _ _ _
    have hf : F.f (v (i+1))=(1-h*s)^2*F.f (v i) := by
      rw [hv];exact quad_step h0.le ht _ h
    exact ⟨hv,hf,by rw [he,he,hf];ring⟩

theorem equal_path (H : Valid p ℓ) (h : ℝ) : EqualPath p ℓ h (rate p ℓ h) := by
  rcases le_or_gt h 0 with hh|hh
  · rw [rate,ite_eq_left hh]
    simpa only [mul_one] using quad_path H H.hp' le_rfl h
  by_cases hi : Interior p ℓ
  · let κ := param hi
    obtain ⟨G,x,hp,hl,hn,ho,hx,hg⟩ := (exact_rate.{0} H h).sharp
    let v := fun n : ℕ => (step G h)^[n] x
    refine ⟨G,v,hp,hl,hn,ho,hx,?_⟩
    have he : Schedule.gain κ h=rate p ℓ h := by
      rw [Schedule.gain,ite_eq_right hh.not_ge,rate_interior hi hh]
    have hr : 0 < rate p ℓ h := he ▸ Schedule.gain_pos κ h
    have hp' : PL G κ.p := by rw [show κ.p=p from param_p hi];exact hp
    have hl' : Strong G κ.lower := by rw [show κ.lower=ℓ from param_lower hi];exact hl
    intro i
    have hv : v (i+1)=step G h (v i) := Function.iterate_succ_apply' _ _ _
    have hu : 0 < G.f (v i) := (hg i).symm ▸ mul_pos (pow_pos hr i) hx
    have hi : G.f (v (i+1))=rate p ℓ h*G.f (v i) := by
      unfold v
      rw [hg,hg,pow_succ',mul_assoc]
    obtain ⟨h₁,h₂⟩ := Schedule.tight_energy hp' hl' hn hu hh.ne' hv (he.symm ▸ hi)
    exact ⟨hv,hi,by rw [h₁,h₂,hi];ring⟩
  rw [rate,ite_eq_right hh.not_ge,dite_eq_right hi]
  unfold scRate
  rcases le_total (1-p*h) (h-1) with hb|hb
  · rw [max_eq_right hb,show (h-1)^2=(1-h*1)^2 by ring]
    exact quad_path H H.hp' le_rfl h
  · rw [max_eq_left hb,mul_comm p h]
    exact quad_path H le_rfl H.hp' h

end Relative
end PL01.Family
