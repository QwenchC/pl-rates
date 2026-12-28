import Papers.PolarPair
/-! The time, radius and angle coordinates of an active wall. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

def gain (a l : ℝ) := √((a-l)/a)
def bar (a l d t : ℝ) := √(d-a*(a-l)*t^2)
def theta (a l d t : ℝ) := arcsin (a*gain a l*t/√d)
def phase (a l d t : ℝ) := -(gain a l*theta a l d t)
def wall (a l d t : ℝ) := polar (phase a l d t) (bar a l d t) (a*t)
def aim (a l d t : ℝ) := side (phase a l d t)
def price (a l d t : ℝ) := (bar a l d t)⁻¹ • aim a l d t

structure Lens (a l d T : ℝ) : Prop where
  hl : 0 < l
  gap : l < a
  ht : 0 < T
  hd : a*(a-l)*T^2 ≤ d

namespace Lens
variable (H : Lens a l d T)
include H
lemma ha : 0 < a := H.hl.trans H.gap
lemma diff : 0 < a-l := sub_pos.mpr H.gap
lemma pos : 0 < d := lt_of_lt_of_le (by have := H.ha;have := H.diff;have := H.ht;positivity) H.hd
lemma kp : 0 < gain a l := sqrt_pos.mpr (div_pos H.diff H.ha)
lemma ks : (gain a l)^2*a=a-l := by
  unfold gain;rw [sq_sqrt (div_pos H.diff H.ha).le,div_mul_cancel₀ _ H.ha.ne']
lemma kl : gain a l < 1 := by
  exact (sqrt_lt' one_pos).mpr (by rw [one_pow,div_lt_one H.ha];linarith [H.hl])

lemma valid (h : t ∈ Icc (0:ℝ) T) : a*(a-l)*t^2 ≤ d :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 2) (mul_pos H.ha H.diff).le).trans H.hd
lemma valid_lt (h : t ∈ Ico (0:ℝ) T) : a*(a-l)*t^2 < d :=
  (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h.2 h.1 (by decide : 2≠0))
    (mul_pos H.ha H.diff)).trans_le H.hd

lemma bs (h : t ∈ Icc (0:ℝ) T) : bar a l d t ^ 2=d-a*(a-l)*t^2 :=
  sq_sqrt (sub_nonneg.mpr (H.valid h))
lemma bp (h : t ∈ Ico (0:ℝ) T) : 0 < bar a l d t :=
  sqrt_pos.mpr (sub_pos.mpr (H.valid_lt h))
lemma sq_ratio (t : ℝ) : (a*gain a l*t/√d)^2=a*(a-l)*t^2/d := by
  rw [div_pow,mul_pow,mul_pow,sq_sqrt H.pos.le]
  congr 1
  linear_combination a*t^2*H.ks

lemma in_range (h : t ∈ Icc (0:ℝ) T) : a*gain a l*t/√d ∈ Icc (0:ℝ) 1 := by
  have hn := h.1;have := H.ha;have := H.kp
  refine ⟨by positivity, le_of_sq_le_sq ?_ zero_le_one⟩
  rw [H.sq_ratio,one_pow,div_le_one H.pos]
  exact H.valid h

lemma cos_eq (h : t ∈ Icc (0:ℝ) T) : cos (theta a l d t)=bar a l d t/√d := by
  rw [theta,cos_arcsin,H.sq_ratio,bar,← sqrt_div (sub_nonneg.mpr (H.valid h))]
  congr 1;field_simp [H.pos.ne']

lemma on_wall (h : t ∈ Icc (0:ℝ) T) : ‖wall a l d t‖^2=d+l*a*t^2 := by
  rw [wall,mag,H.bs h]
  ring
end Lens

end Interp.Anchor
end PL01.Family
