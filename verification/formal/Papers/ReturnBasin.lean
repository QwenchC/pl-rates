import Papers.ReadingSchedule
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Return
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Saturated
variable {q : ℝ} {o : E} {N : ℕ}

omit [CompleteSpace E] in
lemma rebase (ha : Shift α) (h : p≤1) (Z V : E) :
    p*‖Z+α • V‖^2 ≤ p/(1-α*p)*‖Z‖^2+α*‖V‖^2 := by
  rcases ha.nn.eq_or_lt with he|he
  · simp [← he]
  exact Center.rebase ⟨he,ha.lt⟩ h _ _

namespace Back
variable (B : Back α F G R)
include B

lemma observe (z : E) : G.f (up F α z)=(1-α)*(F.f z-α/2*‖F.g z‖^2) ∧
    G.g (up F α z)=(1-α) • F.g z := by
  obtain ⟨x,rfl⟩ := B.onto z
  rw [up,B.pay]
  exact ⟨B.cost x,B.grad x⟩

lemma support (ha : Shift α) (hp : p≤1)
    (H : G.f (up F α x)+⟪G.g (up F α x),up F α y-up F α x⟫+
       tilt α p/2*‖up F α y-up F α x‖^2 ≤ G.f (up F α y)) :
    F.f x+⟪F.g x,y-x⟫+p/2*‖y-x‖^2 ≤ F.f y := by
  let Z := up F α y-up F α x
  let V := F.g y-F.g x
  have he : y-x=Z+α • V := by
    unfold Z V up
    rw [smul_sub]
    abel
  have hv : ‖F.g y‖^2=‖F.g x‖^2+2*⟪F.g x,V⟫+‖V‖^2 := by
    rw [← norm_add_sq_real]
    unfold V
    rw [add_sub_cancel]
  rw [(B.observe x).1,(B.observe y).1,(B.observe x).2,real_inner_smul_left,
    tilt,mul_div_assoc] at H
  have hg : F.f x-α/2*‖F.g x‖^2 + ⟪F.g x,Z⟫ + p/(1-α*p)/2*‖Z‖^2 ≤
      F.f y-α/2*‖F.g y‖^2 := by
    apply le_of_mul_le_mul_left _ ha.gap
    unfold Z
    linarith only [H]
  rw [he,inner_add_right,real_inner_smul_right]
  rw [hv] at hg
  linarith only [hg,rebase ha hp Z V]

theorem basin (ha : Shift α) (H : Valid p ℓ) (U : Admissible F p ℓ)
    (M : Basin G (tilt α p) o) : Basin F p (R o) := by
  have nn : ∀ x,0≤G.f x := fun x =>
    le_trans (mul_nonneg (half_pos M.pos).le (sq_nonneg _)) (M.low x)
  have hv := B.grad o
  rw [grad_zero G nn M.zero] at hv
  have hu := (smul_eq_zero.mp hv.symm).resolve_left ha.gap.ne'
  have hf := B.cost o
  rw [hu,norm_zero,M.zero] at hf
  have hz : F.f (R o)=0 := by
    have h0 := (mul_eq_zero.mp hf.symm).resolve_left ha.gap.ne'
    simpa using h0
  have ho : up F α (R o)=o := B.pay o
  refine ⟨H.hp,?_,hz,U.pl,?_⟩
  · intro y
    have hg := B.support (x:=R o) (y:=y) ha H.hp' (by
      simpa only [ho,M.zero,grad_zero G nn M.zero,inner_zero_left,zero_add] using M.low (up F α y))
    simpa only [hz,hu,inner_zero_left,zero_add] using hg
  obtain ⟨δ,hδ,hg⟩ := M.inner
  have hc : ContinuousAt (up F α) (R o) :=
    (continuous_id.sub (F.cont.const_smul α)).continuousAt
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    (hc (show Metric.ball o δ∈𝓝 (up F α (R o)) by rw [ho];exact Metric.ball_mem_nhds _ hδ))
  exact ⟨ε,hε,fun _ hx _ hy => B.support ha H.hp' (hg _ (he hx) _ (he hy))⟩
end Back

end Relative.Return
end PL01.Family
