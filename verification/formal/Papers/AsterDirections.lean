import Papers.AsterAlign
import Papers.AsterVectors
import Papers.AsterHit
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma regular : lawRegular X.P ∧ lawRegular X.T := by
  refine ⟨?_,X.next.roll.regular X.pos⟩
  by_cases h : X.g=0
  · rw [X.P_atom h]
    exact (atom_roll X.gain).regular X.pos
  rw [X.P_active h]
  exact (X.active h).duo.roll.regular X.pos

lemma atA : EqOn (image X.x X.y X.z X.A) X.X₀ (Ioc X.A.lo X.A.hi) := by
  intro t ht
  have hv : X.V≤ t := X.first.left.ge.trans ht.1.le
  rw [X.iA,X₀,leg₀,start_right hv,way₀,join_left (show t≤reach X.ρ X.s from ht.2)]
lemma atN : EqOn (image X.x X.y X.z X.N) X.X₀ (Ioc X.N.lo X.N.hi) := by
  intro t ht
  have h : reach X.ρ X.s≤ t := X.first.mid.ge.trans ht.1.le
  rw [X.iN,X₀,leg₀,start_right (X.first.early.trans h),way₀,join_right X.first.joint h]
lemma atB : EqOn (image X.x X.y X.z X.B) X.X₁ (Ioc X.B.lo X.B.hi) := by
  intro t ht
  have hv : X.V≤ t := X.next.left.ge.trans ht.1.le
  rw [X.iB,X₁,leg₁,start_right hv,way₁,join_left (show t≤reach X.w X.t from ht.2)]
lemma atJ : EqOn (image X.x X.y X.z X.J) X.X₁ (Ioc X.J.lo X.J.hi) := by
  intro t ht
  have h : reach X.w X.t≤ t := X.next.mid.ge.trans ht.1.le
  rw [X.iJ,X₁,leg₁,start_right (X.next.early.trans h),way₁,join_right X.next.joint h]
lemma follows₁ : follows X.x X.y X.z X.T X.r X.X₁ := by
  apply X.next.roll.follows X.pos
  have h := X.next.duo.align X.atB X.atJ
  rw [X.next.startA,X.next.finishB] at h
  exact h
def H := headA X.x X.y X.z X.k X.ρ X.s X.L X.u X.g
lemma capped : EqOn (image X.x X.y X.z X.H) X.X₀ (Ioc X.H.lo X.H.hi) := by
  rw [H,headA]
  split
  · intro t ht
    exact (lt_irrefl _ (ht.1.trans_le ht.2)).elim
  exact X.atA
lemma follows₀ : follows X.x X.y X.z X.P X.R X.X₀ := by
  by_cases h : X.g=0
  · rw [X.P_atom h]
    intro t ht
    have he : (atomLaw X.pos X.gain).ω t=0 := speed_left (s:=1) (r:=1)
      (fun _ => 1) (by rw [div_one];exact ht.2)
    rw [he,mul_zero,zero_smul]
    ext i
    fin_cases i <;> simp [realize,Planar.point,atom_none X.pos X.gain _ ht.2]
  have hf := (X.active h).duo.roll.follows X.pos ((X.active h).duo.align X.capped X.atN)
  rw [← (X.active h).last_radius,X.P_active h]
  exact hf
end Fit

end PL01.Family.TwoQuery.Pattern
