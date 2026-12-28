import Papers.FanDirection
/-! Paper IV. Global PL for the actual split with a finite regularizer. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)

namespace FanLaw
variable {M : Motion ℓ p K k} {c : ℝ} (H : M.FanLaw c)
include H


theorem two (hP : P≠0) (hu : u ∈ M.arg P) (hv : v ∈ M.arg P) (h : u<v) :
    ‖M.grad P v-M.grad P u‖ ≤ √(1-p)*(M.loss P u + M.loss P v) ∧
    ∀ s ∈ Icc (0:ℝ) 1, 2*p*M.problem.F P ≤ ‖mix (M.grad P u) (M.grad P v) s‖^2 :=
  ⟨M.pair h (H.station hP hu) (H.station hP hv),
    H.pair hP _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv)⟩

theorem all (P g : R2) (hg : M.problem.Sub P g) :
    2*p*M.problem.F P ≤ ‖M.problem.f.g P+g‖^2 := by
  apply H.landscape.all
  intro d
  have hh (t : ℝ) :
      M.problem.F P+t*⟪d,M.problem.f.g P+g⟫+t^2*quad (ℓ:=ℓ) d
        ≤ M.problem.F (P+t • d) := by
    have hs : M.reg P + ⟪g,P+t • d-P⟫ ≤ M.reg (P+t • d) := hg _ (mem_univ _)
    rw [add_sub_cancel_left,real_inner_smul_right,real_inner_comm] at hs
    rw [total,total,inner_add_right]
    have he := quad_id (ℓ:=ℓ) P (P+t • d)
    rw [add_sub_cancel_left,real_inner_smul_right,real_inner_comm] at he
    have hm : quad (ℓ:=ℓ) (t • d)=t^2*quad (ℓ:=ℓ) d := by simp [quad];ring
    rw [hm] at he
    change _ + t*(⟪d,dq ℓ P⟫+_) + _ ≤ _
    linear_combination he+hs
  obtain ⟨g',hg',h⟩ := H.contact_direction _ _ _ _ hh
  exact h.trans (under (H.landscape.compact _) hg' d)

theorem data : M.problem.Data p ℓ where
  hp := M.hp
  low := low_quad M.curve.high.le
  cvx := H.convex
  closed := by
    have hc : Continuous M.reg := continuousOn_univ.mp (H.convex.continuousOn isOpen_univ)
    change IsClosed {w : R2 × ℝ | w.1 ∈ (univ : Set R2) ∧ M.reg w.1 ≤ w.2}
    simp only [mem_univ,true_and]
    exact isClosed_le (hc.comp continuous_fst) continuous_snd
  nn P _ := H.active_PL (H.exists_arg P).1.choose_spec
  pl P _ := H.all P

lemma selected (ht : t ∈ M.arg P) :
    M.problem.Sub P (M.grad P t-M.problem.f.g P) := by
  intro Q _
  have he : M.pen P t=M.reg P := ht
  have hb := (H.exists_arg Q).2 t
  change M.reg P+⟪M.grad P t-dq ℓ P,Q-P⟫ ≤ M.reg Q
  rw [← he,dot]
  simp [grad,dq,pen,lift] at hb ⊢
  linarith only [hb]

end FanLaw

end Motion

end PL01.Family.PG.Fan
