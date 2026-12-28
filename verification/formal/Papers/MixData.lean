import Papers.Band
/-! Positivity, the PL bound and exact agreement at large distance. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap

namespace Matched
variable (D : Matched F J o x p ℓ H Q c σ R Y θ)
include D

lemma mixed_local (A : Coiso W) (P : Limits ℓ σ R ε K d c) (G : Gate V K) (hl : -1 ≤ ℓ) :
    Remote.Local p ℓ 1 (mixVal F J x ε W G) (mixVec F J x ε W G) := by
  apply (D.supports A P G).local_one hl
  · exact fun v => D.nn (P.bounded G _) _
  intro v
  unfold mixVec mixVal
  rw [A.both]
  have hn := mul_nonneg (mul_nonneg D.cpos.1.le (P.coeff G (residual W v)).1)
    (D.nn (P.bounded G (residual W v)) (x+W v))
  linarith only [hn,D.test (P.coeff G (residual W v)) (x+W v),
    sq_nonneg ‖residual W ((ε*gap F J (x+W v)) • G.g (residual W v))‖]

lemma outside (A : Coiso W) (G : Gate V K) (ε : ℝ) (v : V)
    (hv : ‖x-o‖+R+|G.radius| < ‖v‖) :
    mixVal F J x ε W G v=avg F J ε (x+W v) := by
  unfold mixVal
  rcases le_or_gt G.radius ‖residual W v‖ with h|h
  · rw [G.tail _ h,mul_one]
  have h1 : R ≤ ‖x+W v-o‖ := by
    have hh := A.split_norm v
    have he : ‖v‖ ≤ ‖W v‖+‖residual W v‖ := by
      nlinarith [norm_nonneg v,norm_nonneg (W v),norm_nonneg (residual W v)]
    have hz := norm_sub_le (x+W v-o) (x-o)
    rw [show x+W v-o-(x-o)=W v by abel] at hz
    linarith only [hv,h,he,hz,le_abs_self G.radius]
  unfold avg
  rw [(D.same _ h1).1]
  ring

lemma start_strict (ht : t ∈ Ioc (0:ℝ) 1) : F.f x < avg F J t x := by
  have h : F.f x < J.f x := by linarith only [D.pad.close,D.other.high x]
  unfold avg
  linarith only [mul_lt_mul_of_pos_left h ht.1]

lemma step_strict (ht : t ∈ Ioc (0:ℝ) 1) (s : ℝ) : Q*F.f x < avg F J t (probe Y s x) := by
  have h : Q*F.f x < J.f (probe Y s x) := by linarith only [D.pad.clear s,D.other.high (probe Y s x)]
  have hh : Q*F.f x ≤ F.f (probe Y s x) := by
    rcases eq_or_ne s H with he|he
    · rw [he,D.pad.eqn]
    exact (D.pad.strict _ he).le
  unfold avg
  linarith only [mul_lt_mul_of_pos_left h ht.1,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht.2)]

lemma incoming (P : Limits ℓ σ R ε K d c) (G : Gate V K) {v : V} (h : W v=0)
    (hv : v ≠ 0) : F.f x < mixVal F J x ε W G v := by
  rw [mixVal,residual_at,h,map_zero,sub_zero,add_zero]
  exact D.start_strict ⟨mul_pos P.amount.1 (G.pos _ hv),(P.bounded G _).2⟩
end Matched

end PL01.Family.Ties
