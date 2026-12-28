import Papers.AsterAlphaLaw
import Papers.AsterAtom
import Papers.AsterTouch
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
variable {a b c d e h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
variable {f g : ℝ → ℝ}
variable {U D Z : Fin 3 → ℝ} {W W' : ℝ → Fin 3 → ℝ} {Ω Ω' : ℝ → ℝ} {i j : Fin 3}
variable {L S Q F₀ F₂ J₀ J₂ o β' : ℝ} {P T : Law a}
namespace WestLaw
variable (N : WestLaw x y z k V ρ s L α R u γ)
include N

lemma mid_time : (headA x y z k ρ s L u γ).hi=reach ρ s := N.duo.join.trans N.mid
lemma ahead (hs : 0< s) : (headA x y z k ρ s L u γ).lo=V := by rw [headA,ite_eq_right hs.ne'];exact N.left
lemma ahead_le : V≤(headA x y z k ρ s L u γ).lo := by
  rcases N.head.eq_or_lt with hs|hs
  · rw [headA,ite_eq_left hs.symm]
    exact N.early.trans_eq N.mid.symm
  exact (N.ahead hs).ge
lemma all_held (ha : 0<a) (i : Fin 3) : held (N.law ha) R i V R := by
  have h : held (N.law ha) (tailA x y z k s L α u γ).hi i (headA x y z k ρ s L u γ).lo (tailA x y z k s L α u γ).hi := N.duo.roll.all_held ha i
  rw [N.last_radius] at h
  exact h.mono N.ahead_le le_rfl
lemma mid_value : chain (headA x y z k ρ s L u γ) (tailA x y z k s L α u γ) (headA x y z k ρ s L u γ).hi 1=u := by
  have he := N.duo.seam
  rw [chain,glue_l _ _ le_rfl,N.duo.first.endval,he]
  have hl := N.span
  have hy := N.pos
  have hk := N.steep
  change u*γ*L*(0/L+k/(y*L))=u
  rw [N.weight,zero_div,zero_add]
  field_simp
lemma held₁ (ha : 0<a) : held (N.law ha) R 1 V (reach ρ s) := by
  have h : held (N.law ha) (tailA x y z k s L α u γ).hi 1 (headA x y z k ρ s L u γ).lo (headA x y z k ρ s L u γ).hi :=
    N.duo.roll.stop ha 1 ⟨N.duo.first.sheet.sorted,N.duo.pieces.rhs.sorted⟩ N.mid_value
  rw [N.last_radius,N.mid_time] at h
  exact h.mono N.ahead_le le_rfl
lemma held₂ (ha : 0<a) : held (N.law ha) R 2 V V := by
  rcases N.head.eq_or_lt with hs|hs
  · apply held.empty
    rw [N.two,← hs,mul_zero,zero_div]
  have he : chain (headA x y z k ρ s L u γ) (tailA x y z k s L α u γ) (headA x y z k ρ s L u γ).lo 2=(endA x z s L α u γ) 2 := by
    rw [N.duo.start,headA,ite_eq_right hs.ne']
    change u*γ*s*(0/(1/z)+1/z)=u*γ*s/z
    ring
  have h : held (N.law ha) (tailA x y z k s L α u γ).hi 2 (headA x y z k ρ s L u γ).lo (headA x y z k ρ s L u γ).lo :=
    N.duo.roll.stop ha 2 ⟨le_rfl,N.duo.roll.sorted⟩ he
  rwa [N.last_radius,N.ahead hs] at h
lemma contact₀ (ha : 0<a) : contact (N.law ha) R 0 (leg₀ k ρ s L V) g₀ 0 :=
  (Share.zero (fun u _ => N.dx₀ u) N.run.order).contact N.run (N.all_held ha 0)
    le_rfl (fun u _ => N.dx₀ u)
lemma contact₁ (ha : 0<a) : contact (N.law ha) R 1 (leg₀ k ρ s L V) (g₁ x y) (f₀ x L α) := by
  apply N.pay₁.contact N.run (N.held₁ ha) N.late
  intro u hu
  rw [way₀,join_left hu.2,N.pair₀]
lemma contact₂ (ha : 0<a) : contact (N.law ha) R 2 (leg₀ k ρ s L V) (g₂ z)
    (f₂ z ρ s L α) :=
  N.pay₂.at_start N.run (N.held₂ ha) (by rw [N.launch,N.high])
end WestLaw
lemma atom_held (ha : 0<a) (hu : 0<u) (R : ℝ) (i : Fin 3) :
    held (atomLaw ha hu) R i R R := by
  refine (atom_at ha hu i).mono ?_
  intro t ht
  rw [ht,mul_one]
  exact ⟨le_rfl,le_rfl⟩

end PL01.Family.TwoQuery.Pattern
