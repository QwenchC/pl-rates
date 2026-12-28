import Papers.AngularPath
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}

open _root_.PL01.Family.Balanced

lemma reflect (hp : 0<p) (hp' : p≤1) (ha : α*r=w)
    (hb : 1-h-w= -r) (hc : 1-(h-w)*p=r) (a b : ℝ) :
    pt (-r*a) (r*b)=pt a b-h • (solution hp hp').g (pt a b)+
      α • (solution hp hp').g (pt (-r*a) (r*b)) := by
  rw [grad,grad]
  unfold pt
  match_scalars
  · linear_combination a*ha-a*hb
  linear_combination -b*p*ha-b*hc

lemma compare (hp : 0<p) (hp' : p≤1) (hr : 0≤r) (a b : ℝ) :
    ‖(solution hp hp').g (pt (-r*a) (r*b))‖=r*‖(solution hp hp').g (pt a b)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [grad,grad,mul_pow,pt,pt,axes_sq axes.en axes.un axes.eu,axes_sq axes.en axes.un axes.eu]
  ring

lemma alternating (hp : 0<p) (hp' : p≤1) (hr : 0≤r) (ha : α*r=w)
    (hb : 1-h-w= -r) (hc : 1-(h-w)*p=r) (ht : c∈Ioo (-1:ℝ) 1) :
    ∃ V : ℕ → Plane, Return.Path (solution hp hp') h α r c V := by
  let a := √(1-c)
  let b := √(1+c)/p
  have hl : a^2=1-c := sq_sqrt (sub_nonneg.mpr ht.2.le)
  have hu : (p*b)^2=1+c := by
    rw [show p*b=√(1+c) from mul_div_cancel₀ _ hp.ne']
    exact sq_sqrt (by linarith only [ht.1])
  let X (n : ℕ) := (-r)^n*a
  let Y (n : ℕ) := r^n*b
  let V (n : ℕ) := pt (X n) (Y n)
  have step (n : ℕ) : V (n+1)=pt (-r*X n) (r*Y n) := by
    unfold V X Y;rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
  refine ⟨V,?_,?_,?_,?_,?_⟩
  · change 0<(solution hp hp').f (pt ((-r)^0*a) (r^0*b))
    rw [value,pow_zero,pow_zero,one_mul,one_mul,hl]
    exact div_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2)
      (mul_nonneg hp.le (sq_nonneg _))) zero_lt_two
  · intro i
    rw [step]
    exact reflect hp hp' ha hb hc _ _
  · intro i
    rw [step,show V i=pt (X i) (Y i) from rfl,value,value]
    ring
  · intro i
    rw [step]
    exact compare hp hp' hr _ _
  intro i
  have hx : X i^2=(r^i)^2*(1-c) := by
    unfold X;rw [mul_pow,hl,← pow_mul,Nat.mul_comm,pow_mul,neg_sq,← pow_mul,Nat.mul_comm,pow_mul]
  have hy : (p*Y i)^2=(r^i)^2*(1+c) := by
    unfold Y;rw [mul_left_comm p,mul_pow,hu]
  rw [step,show V i=pt (X i) (Y i) from rfl,grad,grad,pt,pt,
    axes_inner axes.en axes.un axes.eu,axes_sq axes.en axes.un axes.eu]
  linear_combination -r*(1+c)*hx+r*(1-c)*hy

end Relative.Angular
end PL01.Family
