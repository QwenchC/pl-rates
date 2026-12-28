import Papers.TrailCloud
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

def cap (d t : ℝ) := max (t-(1-d)) 0
def share (d t : ℝ) := 1-(cap d t/d)^2
def weight (d t u : ℝ) := (cap d t^2-cap d u^2)/(2*d*(t-u))

lemma share_mem (hd : 0<d) (ht : t ∈ Icc (0:ℝ) 1) : share d t ∈ Icc (0:ℝ) 1 := by
  have hh : cap d t/d ≤ 1 := by
    rw [div_le_iff₀ hd]
    exact max_le (by linarith only [ht.2]) (by linarith only [hd])
  constructor
  · exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (div_nonneg (show 0 ≤ cap d t from le_max_right _ _) hd.le) hh 2)
  · exact sub_le_self _ (sq_nonneg _)
lemma share_tip (hd : 0<d) : share d 1=0 := by
  rw [share,cap,show 1-(1-d)=d by ring,max_eq_left hd.le,div_self hd.ne']
  norm_num

variable {u : ℝ}
lemma shares (hd : d ∈ Ioc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (h : u < t) :
    0 ≤ weight d t u ∧ weight d t u ≤ (u+t)/2 ∧
    (u+t)/2-weight d t u ≤ (1-d)*(1-weight d t u) := by
  have h₀ := hd.1
  have h₁ := sub_nonneg.mpr hd.2
  have hw : 0 < t-u := sub_pos.mpr h
  have hp : 0 < 2*d*(t-u) := by positivity
  have hl : cap d u ≤ cap d t := max_le_max (by linarith only [h]) le_rfl
  refine ⟨div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) hl 2)) hp.le,?_,?_⟩
  · rw [weight,div_le_iff₀ hp]
    unfold cap
    by_cases hb : t ≤ 1-d
    · rw [max_eq_right (sub_nonpos.mpr hb),max_eq_right (sub_nonpos.mpr (h.le.trans hb))]
      exact (sub_nonpos.mpr le_rfl).trans (mul_nonneg
        (div_nonneg (add_nonneg hu.1 ht.1) (by norm_num)) hp.le)
    rw [max_eq_left (by linarith only [hb] : 0 ≤ t-(1-d))]
    rcases le_total (1-d) u with hi|hi
    · rw [max_eq_left (sub_nonneg.mpr hi)]
      linarith only [mul_nonneg (mul_nonneg h₁ hw.le) (show 0 ≤ 2-u-t by linarith only [ht.2,hu.2])]
    · rw [max_eq_right (sub_nonpos.mpr hi)]
      have h₂ := mul_nonneg (sub_nonneg.mpr hi) (by linarith only [hu.1,h₁] : 0 ≤ 1-d+u)
      linarith only [mul_nonneg h₀.le h₂,
        mul_nonneg (mul_nonneg h₁ (show 0 ≤ t-(1-d) by linarith only [hb]))
          (show 0 ≤ 1+d-t by linarith only [ht.2,h₀])]
  · suffices (u+t)/2-(1-d) ≤ weight d t u*d by linarith only [this]
    rw [weight,div_mul_eq_mul_div,le_div_iff₀ hp]
    unfold cap
    by_cases hb : t ≤ 1-d
    · rw [max_eq_right (sub_nonpos.mpr hb),max_eq_right (sub_nonpos.mpr (h.le.trans hb))]
      rw [sub_self,zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [h,hb]) hp.le
    rw [max_eq_left (by linarith only [hb] : 0 ≤ t-(1-d))]
    rcases le_total (1-d) u with hi|hi
    · rw [max_eq_left (sub_nonneg.mpr hi)]
      exact le_of_eq (by ring)
    · rw [max_eq_right (sub_nonpos.mpr hi)]
      linarith only [mul_nonneg h₀.le (sq_nonneg (1-d-u))]

end Coin.Trails
end PL01.Family
