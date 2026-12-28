import Papers.JuncoDifferentiate
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}
variable {f g : ℕ → ℝ}

lemma joined (a b : ℝ) (hf : Summable (fun i : ℕ => f i*z^i))
    (hg : Summable (fun i : ℕ => g i*z^i)) :
    value (fun i => a*f i+b*g i) z=a*value f z+b*value g z := by
  simp only [value,add_mul,mul_assoc]
  rw [Summable.tsum_add (hf.mul_left a) (hg.mul_left b),hf.tsum_mul_left,hg.tsum_mul_left]

lemma previous (hf : Summable (fun i : ℕ => f i*z^i))
    (hg : Summable (fun i : ℕ => g i*z^i)) (h₀ : f 0=0) (h : ∀ i,f (i+1)=g i) :
    value f z=z*value g z := by
  rw [value,hf.tsum_eq_zero_add,h₀,zero_mul,zero_add,value,← hg.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [h,pow_succ];ring

lemma initial (f : ℕ → ℝ) : value f 0=f 0 := by
  unfold value
  rw [tsum_eq_single 0 (fun i hi => by simp [zero_pow hi])]
  simp

namespace First
variable (H : First p ℓ x y)
local notation "U" => seq p ℓ x y
local notation "S" => fun n => Coeff.s (seq p ℓ x y n)
local notation "F" => fun n => Coeff.v (seq p ℓ x y n)
local notation "A" => fun n => Coeff.a (seq p ℓ x y n)
local notation "G" => fun n => Coeff.b (seq p ℓ x y n)
local notation "J" => fun n => Coeff.prevA (seq p ℓ x y n)
local notation "K" => fun n => Coeff.prevB (seq p ℓ x y n)
include H
lemma all_aux (hz : |z|<1) :
    Summable (fun i => (U i).a*z^i) ∧ Summable (fun i => (U i).b*z^i) ∧
    Summable (fun i => (U i).prevA*z^i) ∧ Summable (fun i => (U i).prevB*z^i) := by
  have aux (i : ℕ) := (H.bounds i).2.2
  refine ⟨conv (f:=A) ?_ hz,conv (f:=G) ?_ hz,conv (f:=J) ?_ hz,conv (f:=K) ?_ hz⟩
  all_goals
    intro i
    have hi := aux i
    have hy := le_max_left |(U i).a| |(U i).b|
    have hv := le_max_right |(U i).a| |(U i).b|
    have hx := le_max_left |(U i).prevA| |(U i).prevB|
    have hw := le_max_right |(U i).prevA| |(U i).prevB|
    linarith only [hy,hv,hx,hw,hi,abs_nonneg (U i).a,abs_nonneg (U i).prevA]

lemma columns (hz : |z|<1) :
    value J z=z*value A z ∧ value K z=z*value G z ∧
    value A z=value S z/(1-z^2) ∧ value G z=value F z/(1-ℓ*z^2) := by
  obtain ⟨ha,hb,hc,hd⟩ := H.all_aux hz
  have hj : value J z=z*value A z := previous hc ha rfl (fun _ => rfl)
  have hk : value K z=z*value G z := previous hd hb rfl (fun _ => rfl)
  refine ⟨hj,hk,?_,?_⟩
  · have hs := bounded_conv (f:=S) (fun i => (H.bounds i).1) hz
    have e : value A z-value S z=z*value J z := by
      unfold value
      rw [← ha.tsum_sub hs,(ha.sub hs).tsum_eq_zero_add]
      simp only [show (U 0).a=(U 0).s from rfl,sub_self,zero_add]
      rw [← hc.tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [seq,Coeff.update,pow_succ]
      ring
    rw [hj] at e
    rw [eq_div_iff (show 1-z^2≠0 from (wpos hz).ne')]
    linarith only [e]
  · have hv := bounded_conv (f:=F) (fun i => (H.bounds i).2.1) hz
    have e : value G z-value F z=ℓ*z*value K z := by
      unfold value
      rw [← hb.tsum_sub hv,(hb.sub hv).tsum_eq_zero_add]
      simp only [show (U 0).b=(U 0).v from rfl,sub_self,zero_add]
      rw [← hd.tsum_mul_left]
      apply tsum_congr
      intro n
      simp only [seq,Coeff.update,pow_succ]
      ring
    rw [hk] at e
    rw [eq_div_iff (show 1-ℓ*z^2≠0 from (npos H.lt hz).ne')]
    linarith only [e]
end First

end PL01.Family.PG.Transfer.Columns
