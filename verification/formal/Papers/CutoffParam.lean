import Papers.CutoffNumbers
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Cutoff
variable {u v d e g h j a b : ℝ}

def xi (ℓ z : ℝ) := (1-ℓ)*z^2/w z
def line (z t : ℝ) := W z*t/(z*W t)
def scale (ℓ z : ℝ) := xi ℓ z*gamma ℓ z

lemma sign (hl : ℓ<1) (hz : 0<z) (hu : z<1) : 0<scale ℓ z := by
  have ht : |z|<1 := (abs_of_pos hz).trans_lt hu
  exact mul_pos (div_pos (mul_pos (sub_pos.mpr hl) (sq_pos_of_pos hz)) (wpos ht)) (gp hl ht)

lemma identity (hl : ℓ<1) (ht : |t|<1) :
    (gamma ℓ t)^2*(1+xi ℓ t)=1 := by
  rw [gamma,div_pow,ws ht,vs hl ht,xi]
  have h1 := wpos ht
  have h2 := npos hl ht
  change w t/n ℓ t*(1+(1-ℓ)*t^2/w t)=1
  field_simp
  unfold w n
  ring

lemma cancel (hl : ℓ<1) (ht : |t|<1) :
    scale ℓ t*R ℓ t=(1-ℓ)*t^2 := by
  rw [scale,mul_assoc,Orbit.gamma_R hl ht,xi,div_mul_cancel₀ _ (wpos ht).ne']

lemma line_eq (hz : 0<z) (hu : z<1) (ht : t∈Icc (0:ℝ) z) (ℓ : ℝ) :
    xi ℓ z*(line z t)^2=xi ℓ t := by
  have h : |z|<1 := (abs_of_pos hz).trans_lt hu
  have h1 : |t|<1 := (abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hu)
  rw [line,div_pow,mul_pow,mul_pow,ws h,ws h1]
  have := wpos h
  have := wpos h1
  change xi ℓ z*(w z*t^2/(z^2*w t))=xi ℓ t
  unfold xi
  field_simp

lemma line_mem (hz : 0<z) (hu : z<1) (ht : t∈Icc (0:ℝ) z) :
    line z t∈Icc (0:ℝ) 1 := by
  have h := wp ((abs_of_pos hz).trans_lt hu)
  have h1 := wp ((abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hu))
  have he : W z≤W t :=
    sqrt_le_sqrt (sub_le_sub_left (pow_le_pow_left₀ ht.1 ht.2 2) _)
  refine ⟨div_nonneg (mul_nonneg h.le ht.1) (mul_pos hz h1).le,
    (div_le_iff₀ (mul_pos hz h1)).mpr ?_⟩
  rw [one_mul,mul_comm z]
  exact mul_le_mul he ht.2 ht.1 h1.le

lemma point (hl : ℓ<1) (hz : 0<z) (hu : z<1) (ht : t∈Icc (0:ℝ) z)
    (hd : 7/4≤xi ℓ z) :
    211/100*(1-2/5*line z t) ≤ scale ℓ z*(gamma ℓ t+gamma ℓ t) := by
  have h : |z|<1 := (abs_of_pos hz).trans_lt hu
  have h1 : |t|<1 := (abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hu)
  have e := identity hl h1
  rw [← line_eq hz hu ht ℓ] at e
  rw [scale]
  linarith only [bound hd (line_mem hz hu ht) (gp hl h) (gp hl h1) (identity hl h) e]
end Cutoff
end PL01.Family.PG.Transfer
