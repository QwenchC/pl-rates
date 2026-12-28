import Papers.SafeHull
/-! Stability of the face test near a path that rests and then moves
in a straight line. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}
variable {d δ : ℝ} {e : E} {Y : ℝ → E}

def base (d : ℝ) (e : E) (t : ℝ) := (max 0 (t-d)) • e
lemma base_cont (d : ℝ) (e : E) : Continuous (base d e) := by unfold base;fun_prop

def Straight (X : ℝ → E) (d : ℝ) :=
  ∀ s t, 0 ≤ s → s ≤ t → t ≤ d → X ((s+t)/2)=(1/2:ℝ) • (X s+X t)

lemma contact_eq (hs : Contact a m T X P s) (ht : Contact a m T X P t) :
    offset P (gen a m X s) = offset P (gen a m X t) :=
  le_antisymm (hs.2 _ ht.1) (ht.2 _ hs.1)

lemma same (ha : 0 < a) (hm : 0 < m) (hs : Contact a m T X P s) (ht : Contact a m T X P t)
    (he : X ((s+t)/2)=(1/2:ℝ) • (X s+X t)) : s=t := by
  have hq : (s+t)/2 ∈ Icc (0:ℝ) T := by
    constructor <;> linarith [hs.1.1,ht.1.1,hs.1.2,ht.1.2]
  have h1 := hs.2 _ hq
  have h2 := ht.2 _ hq
  simp only [off_eq,gen,he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2),
    mul_pow,norm_add_sq_real,real_inner_smul_right,inner_add_right] at h1 h2
  have hb := mul_nonneg hm.le (sq_nonneg ‖X s-X t‖)
  rw [norm_sub_sq_real] at hb
  by_contra h
  linarith only [h1,h2,hb,mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]

structure Ideal (a m d : ℝ) (e : E) : Prop where
  ha : 0 < a
  hm : 0 < m
  hd : 0 < d
  low : d < 1
  unit : ‖e‖=1
  gap : m*(1-d)^2 < a

namespace Ideal
variable (J : Ideal a m d e)
include J

lemma strict (hs : Contact a m 1 (base d e) P s)
    (ht : Contact a m 1 (base d e) P t) (hst : s<t) :
    m*‖base d e t-base d e s‖^2 < a*(t^2-s^2) := by
  have hx (q : ℝ) (hq : q ≤ d) : base d e q=0 := by
    rw [base,max_eq_left (sub_nonpos.mpr hq),zero_smul]
  have hy (q : ℝ) (hq : d ≤ q) : base d e q=(q-d) • e := by
    rw [base,max_eq_right (sub_nonneg.mpr hq)]
  have hp : s < d := by
    by_contra! h
    apply hst.ne (same J.ha J.hm hs ht ?_)
    rw [hy _ (by linarith),hy s h,hy t (h.trans hst.le)]
    module
  have hz (q : ℝ) (he : q ≤ d) (hc : Contact a m 1 (base d e) P q) : q=0 := by
    have hi := hc.2 0 ⟨le_rfl,zero_le_one⟩
    simp only [off_eq,gen,hx q he,hx _ J.hd.le,norm_zero,inner_zero_right] at hi
    by_contra hn
    linarith only [hi,mul_pos J.ha (sq_pos_of_ne_zero hn)]
  have ht' : d < t := lt_of_not_ge fun h => hst.ne ((hz _ hp.le hs).trans (hz _ h ht).symm)
  rw [hx s hp.le,hy t ht'.le,sub_zero,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht'.le),
    J.unit,mul_one,hz s hp.le hs,zero_pow (by decide : 2≠0),sub_zero]
  have he : t-d ≤ (1-d)*t := by nlinarith [J.hd,ht.1.2]
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr ht'.le) he 2
  apply (mul_le_mul_of_nonneg_left hh J.hm.le).trans_lt
  rw [mul_pow,← mul_assoc]
  exact mul_lt_mul_of_pos_right J.gap (pow_pos (J.hd.trans ht') 2)

end Ideal

end PL01.Family.Interp.CurveHull
