import Papers.JettyPort
import Papers.JettyOver
import Papers.PetalBelow
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}
namespace Free
variable (F : Free x y z k V W)
include F

theorem first (hR : R∈Icc (0:ℝ) 1) :
    First x y z R ((1-x)*bill (1/k) 1 R) (bill z W R) (port k W V) :=
  ⟨F.path hR,no_loss (fun _ _ => F.proj0 _),
   charge (F.path hR).cont (sub_nonneg.mpr F.small) (fun _ _ => F.proj1 _),
   charge_one (F.path hR).cont (fun _ _ => F.proj2 _)⟩
lemma within (hr : r∈Icc (0:ℝ) W) : bill (1/k) 1 r=0 :=
  bill_zero (one_div_pos.mpr F.steep) one_pos
    (by rw [one_div_one_div,F.joint];exact hr)

theorem initial (hr : R∈Icc (0:ℝ) W) :
    First x y z R 0 (bill z W R) (port k W V) := by
  have h := F.first (R:=R) ⟨hr.1,hr.2.trans (F.joint.symm.trans_le (reach_le one_pos k))⟩
  rwa [F.within hr,mul_zero] at h
theorem second (hr : r∈Icc (0:ℝ) W) :
    Second x y z r 0 (bill z W r) (port k W V) := by
  have hf := F.initial hr
  exact ⟨hf.run,hf.own,hf.next,hf.last⟩
end Free

lemma Landing.free (E : Landing x y z k V b) (hk : 0<k) :
    Free x y z k V b := ⟨E.toHub,E.side,hk,E.width⟩

end PL01.Family.TwoQuery.Pattern
