import Papers.CutoffParam
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Cutoff
variable {u v d e g h j a b : ℝ}

def bar (z t : ℝ) := 211/100*(t+2/5*W z/z*(W t-1))

lemma bar_d (_hz : 0<z) (hu : z<1) (ht : t∈Icc (0:ℝ) z) :
    HasDerivAt (bar z) (211/100*(1-2/5*line z t)) t := by
  have hv : |t|<1 := (abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hu)
  have e := ((hasDerivAt_id' t).add
    (((dw hv).sub_const 1).const_mul (2/5*W z/z))).const_mul (211/100)
  convert! e using 1
  rw [line]
  ring

lemma bar_diff (hz : 0<z) (hu : z<1) :
    z*(1+z^2)<bar z z-bar z 0 := by
  have h : |z|<1 := (abs_of_pos hz).trans_lt hu
  have e : W (0:ℝ)=1 := by norm_num [W,w]
  rw [bar,bar,e]
  have h1 : z^2=1-W z^2 := by linarith only [ws h]
  have d : 2/5*W z/z*(W z-1)*(1+W z)= -(2/5)*W z*z := by
    field_simp
    linarith only [congrArg (W z*·) (ws h)]
  have k := mul_lt_mul_of_pos_left (lower (wp h).le) hz
  apply lt_of_mul_lt_mul_right _ (show 0≤1+W z by have := wp h;positivity)
  rw [h1]
  linear_combination k - (211/100)*d

variable (U : Orbit p ℓ z S F)
include U

lemma both (ht : t∈Icc (0:ℝ) z) : t∈Icc (-z) z ∧ -t∈Icc (-z) z := by
  have h := (neg_nonpos.mpr U.hz.le).trans ht.1
  exact ⟨⟨h,ht.2⟩,⟨neg_le_neg ht.2,by linarith only [h]⟩⟩

lemma actual (ht : t∈Icc (0:ℝ) z) :
    HasDerivAt (fun t => scale ℓ z*(R ℓ t*S t-R ℓ (-t)*S (-t)))
      (scale ℓ z*(gamma ℓ t*P ℓ S F t+gamma ℓ t*P ℓ S F (-t))) t := by
  obtain ⟨ht,hv⟩ := both U ht
  have h := U.rsd (U.inside_arc ht)
  have e := (U.rsd (U.inside_arc hv)).comp t (hasDerivAt_neg t)
  have h1 : gamma ℓ (-t)=gamma ℓ t := by simp [gamma,w_even,v_even]
  convert! (h.sub e).const_mul (scale ℓ z) using 1
  rw [h1]
  ring

lemma compare (hs : S (-z)=0) (hf : F (-z)=1) (hd : 7/4≤xi ℓ z) :
    z*(1+z^2)<(1-ℓ)*z^2*S z := by
  have h (t : ℝ) (ht : t∈Icc 0 z) :
      211/100*(1-2/5*line z t)≤ scale ℓ z*(gamma ℓ t*P ℓ S F t+gamma ℓ t*P ℓ S F (-t)) := by
    apply le_trans (point U.lt U.hz U.ht ht hd)
    have h0 : P ℓ S F (-z)=1 := by simp [P,hs,hf]
    obtain ⟨h1,h2⟩ := both U ht
    have hp := (gp U.lt (U.inside_arc h1)).le
    apply mul_le_mul_of_nonneg_left _ (sign U.lt U.hz U.ht).le
    exact add_le_add (le_mul_of_one_le_right hp (h0 ▸ U.end_P h1))
      (le_mul_of_one_le_right hp (h0 ▸ U.end_P h2))
  have e := compare_derivs U.hz.le (fun _ ht => bar_d U.hz U.ht ht)
    (fun _ ht => actual U ht) h
  simp only [neg_zero,hs,mul_zero,sub_zero,sub_self,← mul_assoc,cancel U.lt U.right] at e
  exact (bar_diff U.hz U.ht).trans_le e
end Cutoff
end PL01.Family.PG.Transfer
