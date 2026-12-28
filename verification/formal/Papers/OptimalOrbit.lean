import Papers.NoisyContacts
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

open Direct
lemma coupled (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hz : 0<z)
    (A : Relative.Aligned H e h z) :
    ∃ (κ' : Param) (b d : ℝ) (O : Orbit (param H) κ' b d (amplitude p ℓ h e) h e),
      O.C.z=z ∧ O.C.v=terminal H e z ∧ b=1-delay p ℓ e h ∧ d=offset p ℓ e h := by
  obtain ⟨ht,hc⟩ := from_aligned H he he' A
  have ha := delay_shift H he he' A.step.le
  have hh : h ∈ Ioo 1 (stop (param H) e) := ht ▸ steps_mem H he he' hz.le
  have U : Fit H e h z (terminal H e z) := ht ▸ best_fit H he he' hz
  let L : Link (param H) (param (ha.inside H)) (1-delay p ℓ e h) :=
    ⟨ha.gap,ha.scaled_a H,ha.scaled_m H⟩
  let C := U.pattern he he' hh
  have hd : 1+(1-delay p ℓ e h)*offset p ℓ e h=h := by
    rw [offset,ha.right_sub]
    ring
  have hp : (1-(1-delay p ℓ e h))*amplitude p ℓ h e=h*e := by
    rw [sub_sub_cancel,paid H he he' A.step.le]
  have heq : cos C.sumAng=e := by rw [show C.sumAng=_ from U.normal he he' hh];exact hc
  exact ⟨_,_,_,⟨L,C,hd,hp,heq,he,he',hz,sub_pos.mpr (ha.hgt A.step),
    sub_le_self _ ha.nn⟩,rfl,rfl,rfl,rfl⟩

theorem optimal (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (B : Best p ℓ e h) :
    ∃ (κ' : Param) (b d : ℝ), Nonempty (Orbit (param H) κ' b d (amplitude p ℓ h e) h e) := by
  obtain ⟨z,hz,A⟩ := (best_iff_aligned H he he').mp B
  obtain ⟨κ',b,d,O,_⟩ := coupled H he he' hz.1 A
  exact ⟨κ',b,d,⟨O⟩⟩

namespace Orbit
variable (O : Orbit κ κ' b d r h e)
include O
lemma short : 1<h := O.step ▸ (lt_add_of_pos_right (1:ℝ) (mul_pos O.L.pos O.hd))
lemma pos : 0<h := zero_lt_one.trans O.short
lemma earlier : h<2 := by
  have hd := O.C.step'
  have hm := mul_le_of_le_one_left O.hd.le O.le
  have h1 : d<1 := by
    have hc := O.C.exact_rate
    have hs := O.C.rlt
    have hf := Family.quad_sharp κ'.lower_le.le zero_lt_one le_rfl κ'.pl_lt.le (1+d)
    obtain ⟨F,y,pl,low,nn,_,hy,w⟩ := hf
    have t := hc.upper F pl low nn y 1
    rw [w] at t
    simp only [pow_one,mul_one,show 1-(1+d)= -d by ring,neg_sq] at t
    exact lt_of_le_of_lt ((sq_le_sq₀ O.hd.le O.C.rpos.le).mp (le_of_mul_le_mul_right t hy)) hs
  linarith only [O.step,h1,hm]

end Orbit

end Relative.ScalePath
end PL01.Family
