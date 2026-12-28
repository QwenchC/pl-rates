import Papers.IrisPeak
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}

namespace Endpoint
lemma delta_bound (hK : 0<K) (hu : K≤3/125) (hR : R∈Icc (-(17/10):ℝ) 0)
    (he : 0≤η) (hv : |v|≤1/6) (hd : D≤-(27/50)) :
    D*(η+K+K*R*v)+K^2*R^2≤-(3/10)*K := by
  have hrv : R*v≥-(17/60) := by
    nlinarith only [mul_le_mul_of_nonpos_left (abs_le.mp hv).2 hR.2,hR.1]
  have h₁ : 43/60*K≤η+K+K*R*v := by
    linarith [mul_le_mul_of_nonneg_left hrv hK.le]
  have h₂ := mul_le_mul_of_nonneg_right hd ((show 0≤43/60*K by positivity).trans h₁)
  have h₃ : R^2≤289/100 := by nlinarith [hR.1,hR.2]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg K),
    mul_le_mul_of_nonneg_right hu hK.le,hK]

lemma second (hK : 0<K) (hu : K≤3/125) (hR : R∈Icc (-(17/10):ℝ) 0)
    (he : 0≤η) (hv : |v|≤1/6) (hd : D≤-(27/50))
    (ht : η=K+K*R*v+D*v^2) (hf : f=a+b*v+(1/16)*v^2)
    (h₀ : 1/160≤f) (hb : 0≤b+(1/16)*v) :
    η^2*f≤K^2*a+v*(2*K^2*R*a+K^2*b) := by
  have h₁ := delta_bound hK hu hR he hv hd
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by linarith : 0≤f)
  have h₃ := mul_le_mul_of_nonneg_left h₀ hK.le
  have h₄ := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (sq_nonneg K) hR.2) hb
  have h₅ := mul_le_mul_of_nonneg_right hu hK.le
  have h₆ : K^2/16+2*K^2*R*(b+(1/16)*v)+(D*(η+K+K*R*v)+K^2*R^2)*f≤0 := by
    linarith only [h₂,h₃,h₄,h₅,hK]
  have h₇ := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg v) h₆
  rw [ht,hf] at h₇ ⊢
  linarith only [h₇]

lemma scaled (hK : 0<K) (ht : K=e*h) (hh : 39/5<h)
    (hf : 1/100<f) (hb : b∈Ioo (1/72:ℝ) (1/60))
    (ha : 2*K*A*f+K^2*b=-(e^2)) : A/K∈Icc (-(17/10):ℝ) 0 := by
  have hk : e^2<K^2/60 := by
    rw [ht,mul_pow]
    have he : 0<e := pos_of_mul_pos_left (ht ▸ hK) (by linarith)
    nlinarith only [mul_lt_mul_of_pos_left (show 60<h^2 by nlinarith) (sq_pos_of_pos he)]
  rw [mem_Icc,le_div_iff₀ hK,div_le_iff₀ hK]
  constructor
  · apply le_of_mul_le_mul_left _ (show 0<2*K*f by nlinarith)
    linarith only [ha,hk,sq_nonneg K,mul_lt_mul_of_pos_left hf (sq_pos_of_pos hK),
      mul_lt_mul_of_pos_left hb.2 (sq_pos_of_pos hK)]
  · apply le_of_mul_le_mul_left _ (show 0<2*K*f by nlinarith)
    linarith only [ha,sq_nonneg e,mul_lt_mul_of_pos_left hb.1 (sq_pos_of_pos hK),sq_nonneg K]
end Endpoint

end PL01.Family.TwoQuery.Slate
