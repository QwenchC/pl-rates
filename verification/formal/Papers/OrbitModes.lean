import Papers.RawOrbit
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
variable {S F : ℝ → ℝ}

def P (ℓ : ℝ) (S F : ℝ → ℝ) (t : ℝ) := F t-ℓ*t*S t
def Q (S F : ℝ → ℝ) (t : ℝ) := S t-t*F t
def R (ℓ t : ℝ) := W t*V ℓ t
def gamma (ℓ t : ℝ) := W t/V ℓ t
lemma R_even (ℓ t : ℝ) : R ℓ (-t)=R ℓ t := by rw [R,w_even,v_even,R]
lemma gp (hl : ℓ<1) (ht : |t|<1) : 0<gamma ℓ t := div_pos (wp ht) (vp hl ht)
lemma Rp (hl : ℓ<1) (ht : |t|<1) : 0<R ℓ t := mul_pos (wp ht) (vp hl ht)

namespace Orbit
variable (U : Orbit p ℓ z S F)
include U
lemma inside_arc (ht : t∈Icc (-z) z) : |t|<1 := (abs_le.mpr ht).trans_lt U.ht
lemma right : |z|<1 := (abs_of_pos U.hz).trans_lt U.ht
lemma left : |-z|<1 := by simpa using U.right

lemma dP (ht : |t|<1) : HasDerivAt (P ℓ S F) ((p-ℓ)*S t/w t) t := by
  have hw := wpos ht
  have hv := npos U.lt ht
  convert! (U.df t ht).sub ((((hasDerivAt_id' t).const_mul ℓ).mul (U.ds t ht))) using 1
  field_simp
  unfold w
  ring

lemma dQ (ht : |t|<1) : HasDerivAt (Q S F) ((1-p)*t*S t/w t) t := by
  have hw := wpos ht
  have hv := npos U.lt ht
  convert! (U.ds t ht).sub ((hasDerivAt_id' t).mul (U.df t ht)) using 1
  field_simp
  unfold n
  ring

lemma dT (ht : |t|<1) : HasDerivAt (P p S F) ((ℓ-p)*t*F t/n ℓ t) t := by
  have hw := wpos ht
  have hv := npos U.lt ht
  convert! (U.df t ht).sub (((hasDerivAt_id' t).const_mul p).mul (U.ds t ht)) using 1
  field_simp
  unfold w
  ring

lemma wsd (ht : |t|<1) : HasDerivAt (fun u => W u*S u) (W t*F t/n ℓ t) t := by
  have hw := wp ht
  have hv := vp U.lt ht
  convert! (dw ht).mul (U.ds t ht) using 1
  rw [show w t=W t^2 from (ws ht).symm,show n ℓ t=V ℓ t^2 from (vs U.lt ht).symm]
  field_simp
  ring

lemma vfd (ht : |t|<1) : HasDerivAt (fun u => V ℓ u*F u) (p*V ℓ t*S t/w t) t := by
  have hw := wp ht
  have hv := vp U.lt ht
  convert! (dv U.lt ht).mul (U.df t ht) using 1
  rw [show w t=W t^2 from (ws ht).symm,show n ℓ t=V ℓ t^2 from (vs U.lt ht).symm]
  field_simp
  ring

lemma rsd (ht : |t|<1) : HasDerivAt (fun u => R ℓ u*S u) (gamma ℓ t*P ℓ S F t) t := by
  have hw := wp ht
  have hv := vp U.lt ht
  convert! ((dw ht).mul (dv U.lt ht)).mul (U.ds t ht) using 1
  simp only [Pi.mul_apply,gamma,P]
  rw [show w t=W t^2 from (ws ht).symm,show n ℓ t=V ℓ t^2 from (vs U.lt ht).symm]
  field_simp
  ring

lemma rfd (ht : |t|<1) : HasDerivAt (fun u => R ℓ u*F u) ((p*S t-t*F t)/gamma ℓ t) t := by
  have hw := wp ht
  have hv := vp U.lt ht
  convert! ((dw ht).mul (dv U.lt ht)).mul (U.df t ht) using 1
  simp only [Pi.mul_apply,gamma]
  rw [show w t=W t^2 from (ws ht).symm,show n ℓ t=V ℓ t^2 from (vs U.lt ht).symm]
  field_simp
  ring
end Orbit
end PL01.Family.PG.Transfer
