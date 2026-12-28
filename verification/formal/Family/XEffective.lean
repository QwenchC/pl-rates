import Family.XGlobal
/-! Algebra of the effective noiseless parameters, including zero error. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

def left (p h e : ℝ) := 1-h*(1-e)*p
def right (h e : ℝ) := h-1+h*e
def bench (p h e : ℝ) := max (left p h e) (right h e)

lemma right_pos (hh : 1<h) (he : 0≤e) : 0 < right h e :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr hh) (mul_nonneg (zero_lt_one.trans hh).le he)

structure Shift (α : ℝ) : Prop where
  nn : 0 ≤ α
  lt : α < 1

theorem effective (H : Valid p ℓ) (hh : 1<h) (he : 0≤e) :
    ∃ α, Shift α ∧ weighted p ℓ h α=(h*e)^2 := by
  rcases he.eq_or_lt with hz|hz
  · exact ⟨0,⟨le_rfl,zero_lt_one⟩,by simp [weighted,hz.symm]⟩
  obtain ⟨t,⟨C,hw⟩,_⟩ := invert H hh hz
  exact ⟨t,⟨C.pos.le,C.lt⟩,hw⟩

namespace Shift
variable (C : Shift α)
include C

lemma den (hp : p ≤ 1) : 0 < 1-α*p :=
  sub_pos.mpr ((mul_le_of_le_one_right C.nn hp).trans_lt C.lt)
lemma gap : 0<1-α := sub_pos.mpr C.lt
lemma hgt (hh : 1<h) : 1<adjusted α h := by
  rw [adjusted,lt_div_iff₀ C.gap]
  linarith only [hh]
lemma right_sub : (1-α)*(adjusted α h-1)=h-1 := by
  rw [mul_sub,adjusted,mul_div_cancel₀ _ C.gap.ne'];ring
lemma left_sub (hp : p ≤ 1) : (1-α*p)*(1-tilt α p*adjusted α h)=1-h*p := by
  have := C.den hp
  have := C.gap
  unfold tilt adjusted
  field_simp
  ring
lemma upper_lt (hp : p < 1) : tilt α p < 1 := by
  rw [tilt,div_lt_one (C.den hp.le)]
  linarith only [hp]
lemma range (H : Valid p ℓ) : Valid (tilt α p) (tilt α ℓ) := by
  rcases C.nn.eq_or_lt with h|h
  · simpa [h.symm,tilt] using H
  exact Lag.range ⟨h,C.lt⟩ H
lemma inside (H : Interior p ℓ) : Interior (tilt α p) (tilt α ℓ) := by
  obtain ⟨hp,_,hl,_⟩ := C.range H.valid
  refine ⟨hp,C.upper_lt H.hp',hl,?_⟩
  rw [tilt,tilt,div_lt_div_iff₀ (C.den (H.hl'.trans H.hp').le) (C.den H.hp'.le)]
  linarith only [mul_pos C.gap (sub_pos.mpr H.hl')]
lemma solves (H : Valid p ℓ) (he : 0 ≤ e) (hb : weighted p ℓ h α=(h*e)^2) :
    factorSq p ℓ h e = price p ℓ h α := by
  rcases C.nn.eq_or_lt with h₁|h₁
  · rw [← h₁,weighted] at hb
    rw [← h₁,price]
    have h2 : h=0 ∨ e=0 := mul_eq_zero.mp (by nlinarith only [hb])
    rcases h2 with hz|hz
    · rcases eq_or_ne e 0 with hx|hx <;> simp [hz,hx,adjusted,amp,factorSq,rate]
    · simp [hz,tilt,adjusted,factorSq]
  exact price_eq H he ⟨h₁,C.lt⟩ hb
end Shift
end Relative
end PL01.Family
