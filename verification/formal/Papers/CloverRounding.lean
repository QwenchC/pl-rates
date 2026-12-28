import Papers.CloverPerturb
import Papers.CloverTable
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Decimals
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {p h b d h' b' d' : ℝ}
open scoped RealInnerProductSpace

lemma from_guarantee (H : Lift.convexPL p F) {Q : ℝ} (hh : 0≤h)
    (bound : F.f (result F h b d)≤Q*F.f 0) (h' b' d' : ℝ) :
    F.f (result F h' b' d')≤(√Q+budget h b d h' b' d')^2*F.f 0 := by
  have hz := nonneg H 0
  have hi : radius F (result F h b d)≤√Q*radius F 0 := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (rad_nonneg F 0))
    rw [mul_pow,size_sq H,size_sq H]
    have hq : Q≤√Q^2 := by
      rcases le_total 0 Q with h|h
      · exact (Real.sq_sqrt h).ge
      exact h.trans (sq_nonneg _)
    linarith only [bound,mul_le_mul_of_nonneg_right hq hz]
  have he : radius F (result F h' b' d')≤(√Q+budget h b d h' b' d')*radius F 0 := by
    rw [add_mul]
    exact (distance H _ (result F h b d)).trans (add_le_add hi (displacement H hh b d h' b' d'))
  have ht := pow_le_pow_left₀ (rad_nonneg F _) he 2
  rw [size_sq H,mul_pow,size_sq H] at ht
  linarith

/-- Paper III, Appendix. Errors in all three coefficients, including the
    error in the point where the second gradient is observed. -/
theorem rounded (H : Lift.convexPL p F) (hp : p∈Ioo (0:ℝ) 1) (h' b' d' : ℝ) :
    F.f (result F h' b' d') ≤
      (√(objective p)+budget (firstStep p) (nextStep p) (retained p) h' b' d')^2*F.f 0 := by
  obtain ⟨hh,_,_,hu,_⟩ := deterministic.{u} hp.1 hp.2
  have hb := hu E F H
  rw [policy_eq] at hb
  exact from_guarantee H (zero_le_one.trans hh.le) hb h' b' d'

/-- A bound involving only the four printed numbers, with no request for
    the exact first step or for another evaluation of the implicit system. -/
def printedBound (h b q : ℕ) :=
  let u : ℝ := 1/(2*(10:ℝ)^6)
  (√((q:ℝ)/10^10+1/(2*10^10))+
    ((1+(b:ℝ)/10^6)*u+(1+(h:ℝ)/10^6+u)*u+u))^2

theorem implementation (H : Lift.convexPL p F) (hp : p∈Ioo (0:ℝ) 1)
    {h b d q : ℕ} (hr : Printed (numbers p) h b d q) :
    F.f (result F ((h:ℝ)/10^6) ((b:ℝ)/10^6) ((d:ℝ)/10^6))≤printedBound h b q*F.f 0 := by
  obtain ⟨ha,hb,hd,hq⟩ := hr
  simp only [close,numbers,Nat.cast_pow,Nat.cast_ofNat] at ha hb hd hq
  have hm : 0≤firstStep p := zero_le_one.trans (deterministic.{u} hp.1 hp.2).1.le
  have ha' : firstStep p≤ (h:ℝ)/10^6+1/(2*10^6) := by linarith [(abs_lt.mp ha).2]
  have hq' : objective p≤ (q:ℝ)/10^10+1/(2*10^10) := by linarith [(abs_lt.mp hq).2]
  rw [abs_sub_comm] at ha hb hd
  apply (rounded H hp _ _ _).trans
  dsimp only [printedBound,budget]
  rw [abs_of_nonneg (by positivity : 0≤(b:ℝ)/10^6),add_assoc 1 ((h:ℝ)/10^6) _]
  gcongr
  exact nonneg H _

end PL01.Family.TwoQuery.Slate.Decimals
