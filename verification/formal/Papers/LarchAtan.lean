import Papers.LarchArc
import PL01.AtanCheck
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Direct.Decimal
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Bounds
variable {κ : Param} {p ℓ e h z v x y r l u w : ℝ}
variable {a b c d i j : ℤ}

open PL01.Numeric

def fine (a : ℤ) := a.toNat*10^34
def encloses (k : ℕ) (a b c d : ℤ) (m n : ℕ) :=
  ok true (fine a) m k && ok false (fine b) n k &&
    decide (0≤a ∧ 0≤b ∧
      c*(scale:ℤ)^3≤D*2^k*((m:ℤ)*scale^2-(m:ℤ)^3) ∧
      D*2^k*(n:ℤ)≤d*scale)

lemma value_fine (h : 0≤a) : val (fine a)=q a := by
  rw [val,fine,q,scale,D]
  push_cast
  rw [← Int.cast_natCast (R:=ℝ) a.toNat,Int.toNat_of_nonneg h]
  ring

lemma lo_clear {X Y t m r : ℝ} (hx : 0<X) (hy : 0<Y)
    (h : t*X^3 ≤ Y*r*(m*X^2-m^3)) : t/Y ≤ r*(m/X-(m/X)^3) := by
  field_simp
  linarith only [h]
lemma hi_clear {X Y t m r : ℝ} (hx : 0<X) (hy : 0<Y)
    (h : Y*r*m ≤ t*X) : r*(m/X) ≤ t/Y := by
  field_simp
  linarith only [h]

lemma arc (k : ℕ) (c d : ℤ) (m n : ℕ) (hx : Box x a b) (h : encloses k a b c d m n=true) :
    Box (arctan x) c d := by
  unfold encloses at h
  obtain ⟨he,hf⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp he
  obtain ⟨ha₀,hb₀,hu,hv⟩ := of_decide_eq_true hf
  have hl : (2:ℝ)^k*(val m-val m^3) ≤ arctan x := by
    have hm : 0≤val m := div_nonneg (by positivity) scale_pos.le
    exact (mul_le_mul_of_nonneg_left (small_atan hm).1 (by positivity : (0:ℝ)≤2^k)).trans
      ((checked.1 ha).trans (arctan_strictMono.monotone ((value_fine ha₀).trans_le hx.lo)))
  have hh : arctan x≤(2:ℝ)^k*val n := by
    have hn : 0≤val n := div_nonneg (by positivity) scale_pos.le
    exact ((arctan_strictMono.monotone (hx.hi.trans_eq (value_fine hb₀).symm)).trans
      (checked.2 hb)).trans (mul_le_mul_of_nonneg_left (small_atan hn).2 (by positivity))
  have h₁ := (Int.cast_le (R:=ℝ)).mpr hu
  have h₂ := (Int.cast_le (R:=ℝ)).mpr hv
  push_cast at h₁ h₂
  exact ⟨(lo_clear scale_pos plus h₁).trans hl,hh.trans (hi_clear scale_pos plus h₂)⟩

lemma unit (a : ℤ) : Box (q a) a a := ⟨le_rfl,le_rfl⟩

lemma trig {l₁ l₂ r₁ r₂ : ℤ} (hl : 0≤q a)
    (hx : arctan (q a)≤x) (hy : x≤arctan (q b))
    (hs : Box (q a/√(1+q a^2)) l₁ l₂) (ht : Box (q b/√(1+q b^2)) r₁ r₂)
    (hu : Box (1/√(1+q a^2)) c d) (hv : Box (1/√(1+q b^2)) i j) :
    Box (sin x) l₁ r₂ ∧ Box (cos x) i d := by
  have ha := arctan_nonneg.mpr hl
  have hb := Real.arctan_lt_pi_div_two (q b)
  have h₀ := ha.trans hx
  have h₁ := hy.trans_lt hb
  rw [← sin_arctan] at hs ht
  rw [← cos_arctan] at hu hv
  have sl := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h₁.le hx
  have su := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb.le hy
  have cl := Real.cos_le_cos_of_nonneg_of_le_pi h₀ (by linarith [Real.pi_pos]) hy
  have cu := Real.cos_le_cos_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]) hx
  exact ⟨⟨hs.lo.trans sl,su.trans ht.hi⟩,hv.lo.trans cl,cu.trans hu.hi⟩


end PL01.Family.Relative.Direct.Decimal
