import Papers.DirectSite
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Direct
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

lemma end_poly (κ : Param) (h e : ℝ) :
    test κ h e=(1+e)*κ.A*(h-1)^2+(1+e+κ.a-κ.m+κ.A*e)*(h-1)+e := by
  unfold test right
  ring

lemma end_mono (κ : Param) (he : 0≤e) :
    StrictMonoOn (fun h => test κ h e) (Ici 1) := by
  intro x hx y _ hxy
  simp only [end_poly]
  have hg : 0 < 1+e+κ.a-κ.m+κ.A*e := by
    linarith only [he,κ.ha,κ.hm,mul_nonneg κ.Apos.le he]
  exact add_lt_add_left
    (add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hx)
        (sub_le_sub_right hxy.le _) _) (mul_nonneg (by positivity) κ.Apos.le))
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy 1) hg)) _

lemma at_two (κ : Param) (he : 0≤e) : 1≤test κ 2 e := by
  rw [end_poly]
  unfold Param.A
  nlinarith only [he,κ.ha,mul_nonneg κ.hA.le he]

lemma end_exists (κ : Param) (he : 0≤e) (he' : e<1) :
    ∃! h, 1<h ∧ test κ h e=1 := by
  have h1 : test κ 1 e<1 := by simpa [test,right]
  have cont : Continuous (fun h => test κ h e) := by unfold test right;fun_prop
  obtain ⟨k,hk,ht⟩ := intermediate_value_Icc (a:=(1:ℝ)) (b:=2) one_le_two cont.continuousOn
    (show (1:ℝ) ∈ Icc _ _ from ⟨h1.le,at_two κ he⟩)
  have hs := end_mono κ he
  exact ⟨k,⟨(hs.lt_iff_lt (le_refl (1:ℝ)) hk.1).mp (h1.trans_eq ht.symm),ht⟩,
    fun y hy => hs.injOn hy.1.le hk.1 (hy.2.trans ht.symm)⟩

def stop (κ : Param) (e : ℝ) :=
  if h : 0≤e ∧ e<1 then (end_exists κ h.1 h.2).exists.choose else 1

theorem stop_spec (κ : Param) (he : 0≤e) (he' : e<1) :
    1<stop κ e ∧ test κ (stop κ e) e=1 := by
  rw [stop,dite_eq_left (And.intro he he')]
  exact (end_exists κ he he').exists.choose_spec

lemma stop_iff (κ : Param) (he : 0≤e) (he' : e<1) (hh : 1≤h) :
    h<stop κ e ↔ test κ h e<1 := by
  have hs := stop_spec κ he he'
  exact ((end_mono κ he).lt_iff_lt hh hs.1.le).symm.trans (by rw [hs.2])

lemma stop_le (κ : Param) (he : 0≤e) (he' : e<1) : stop κ e≤2 :=
  le_of_not_gt fun h => (at_two κ he).not_gt ((stop_iff κ he he' one_le_two).mp h)

end Relative.Direct
end PL01.Family
