import Papers.JetAverage
/-! Membership of the instantaneous wall in the fixed, finite list. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
namespace Trace
variable (H : Trace P δ)
variable {A B : E × ℝ}
namespace Jet
variable {H : Trace P δ} (J : H.Jet s)
include J

open Module Submodule
lemma in_list [FiniteDimensional ℝ E] (h : H.Balanced) (hw : 0 < H.W s)
    (hp : 0 < H.σ s) : H.center s ∈ P.faces := by
  let S := {i | 0 < H.wt s i}
  let N := fun i => H.N i s
  have hc : H.base s ∈ span ℝ (N '' S) := by
    rw [H.base_eq hp]
    apply Submodule.sum_mem
    intro i _
    rcases (J.nn i).eq_or_lt with he|he
    · simp [weight,← he]
    exact Submodule.smul_mem _ _ (subset_span (mem_image_of_mem N (show i ∈ S from he)))
  apply member (x:=H.Y s) (fun _ => rfl) hc rfl
    (mul_pos (P.hl.trans_lt P.ha) (H.positive_time J.h)) (J.aligned h hw hp)
  · exact fun i hi => H.contact h J.h hw i (J.support hi)
  · intro i hi
    have h₁ := J.support (i:=i) hi
    have h₂ := J.active hp
    unfold G Arena.slack at h₁;unfold gap at h₂
    linarith only [h₁,h₂]
  intro i hi
  have he := J.forced h hw (i:=i) hi
  rw [J.priced hp,real_inner_smul_right,← J.common h hw hp] at he
  exact mul_left_cancel₀ hp.ne' he

lemma zero_price (he : H.σ s=0) : deriv H.U s=0 := by
  rw [J.force]
  apply Finset.sum_eq_zero
  intro i _
  have hi : H.wt s i ≤ H.σ s := Finset.single_le_sum (f:=H.wt s)
    (fun j _ => J.nn j) (Finset.mem_univ i)
  rw [le_antisymm (hi.trans_eq he) (J.nn i),zero_smul]
end Jet

def D (_H : Trace P δ) (A : E × ℝ) := ‖A.1‖^2-2*P.l*(A.2-δ)
def budget (A : E × ℝ) (s : ℝ) := H.D A-P.a*(P.a-P.l)*(H.τ s)^2

namespace Jet
variable {H : Trace P δ} (J : H.Jet s)
include J
lemma balance (h : H.Balanced) (hw : 0 < H.W s) (hp : 0 < H.σ s) :
    H.budget (H.center s) s * H.σ s=(P.a-P.l)*H.R s*H.ρ s := by
  have he := H.norm_n (H.center s) s
  rw [J.active hp,mul_zero,add_zero] at he
  have hf := J.common h hw hp
  rw [base,he,Q] at hf
  unfold budget D;linarith only [hf]

lemma compare (h : H.Balanced) (hw : 0 < H.W s) (hp : 0 < H.σ s) (A : E × ℝ) :
    deriv (H.Z A.1) s=(P.l*H.gap A s+
      (H.D A-H.D (H.center s)-‖A.1-(H.center s).1‖^2)/2)*H.σ s := by
  have hs := H.norm_n (H.center s) s
  rw [J.active hp,mul_zero,add_zero] at hs
  have he : ‖A.1-(H.center s).1‖^2=‖H.n A.1 s‖^2-
      2*⟪H.n A.1 s,H.base s⟫+‖H.base s‖^2 := by
    rw [← norm_sub_sq_real,base,n,n,add_sub_add_left_eq_sub]
  rw [(J.dZ h hw A.1).deriv,J.priced hp,← J.common h hw hp,real_inner_smul_right,
    he,H.norm_n A s,base,hs]
  unfold D;ring

lemma falling (h : H.Balanced) (hw : 0 < H.W s) (hz : H.σ s=0) (c : E) :
    deriv (H.Z c) s < 0 := by
  have he := J.split
  rw [hz,add_zero] at he
  rw [(J.dZ h hw c).deriv,J.zero_price hz,inner_zero_right,Q,hz,mul_zero,add_zero,he,mul_one]
  exact sub_neg.mpr (mul_pos (sub_pos.mpr P.ha) (H.rpos hw))

end Jet

end Trace

end PL01.Family.Interp.Billiard
