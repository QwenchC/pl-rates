import Papers.MeanSlack
/-! Paper V. The optimal step and the exact coefficient of the coordinate gain. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative.OneQuery
open Module
variable {p ℓ e h α R r τ m b t : ℝ} {F : Smooth E} {x y g v u w z : E}

variable {d : ℕ} {U : OrthonormalBasis (Fin d) ℝ E} {W : Fin d → E}


lemma long (H : Valid p ℓ) (hp : p<1) (he : 0 ≤ e) (he' : e<1)
    (B : Best p ℓ e h) : 1<h := by
  by_cases hi : Interior p ℓ
  · obtain ⟨_,_,hz⟩ := (best_iff_aligned hi he he').mp B
    exact hz.step
  have heq := (unique_best H he he').unique B (edge_best H hi he he')
  rw [heq,scStep]
  have hh := H.hp
  apply (one_lt_div (by positivity)).mpr
  nlinarith only [mul_pos (sub_pos.mpr hp) (sub_pos.mpr he')]

def bonus (p ℓ h e : ℝ) := p*h*e*(√(factorSq p ℓ h e)-h*e)

lemma root (H : Valid p ℓ) (hh : 1<h) (he : 0<e) :
    ∃ α, Lag α ∧ weighted p ℓ h α=(h*e)^2 ∧
      √(factorSq p ℓ h e)=h*e/α ∧
      h^2/(2*α)*((1-α)*(2*p*e^2))=bonus p ℓ h e := by
  obtain ⟨α,⟨C,hw⟩,_⟩ := invert H hh he
  have ha := C.pos
  have ht := zero_lt_one.trans hh
  have hr : √(factorSq p ℓ h e)=h*e/α := by
    rw [(show Shift α from ⟨ha.le,C.lt⟩).solves H he.le hw]
    rw [weighted] at hw
    have hq : price p ℓ h α=(h*e/α)^2 := by rw [div_pow,← hw];field_simp
    rw [hq,sqrt_sq (by positivity)]
  refine ⟨α,C,hw,hr,?_⟩
  rw [bonus,hr]
  field_simp

theorem bonus_size (H : Valid p ℓ) (hp : p<1) (he : 0<e) (he' : e<1)
    (B : Best p ℓ e h) : 0<bonus p ℓ h e ∧ bonus p ℓ h e ≤ 1 ∧ factorSq p ℓ h e<1 := by
  obtain ⟨α,C,_,hr,hg⟩ := root H (long H hp he.le he' B) he
  have hh := B.1
  have ha := C.pos
  have htt := C.lt
  have h₀ := H.hp
  have hs : factorSq p ℓ h e < 1 := lt_of_le_of_lt (B.2 1)
    ((contracts H he.le).mpr ⟨zero_lt_one,by linarith,he'⟩)
  have hm : √(factorSq p ℓ h e) ≤ 1 := Real.sqrt_le_one.mpr hs.le
  have ht : h*e<√(factorSq p ℓ h e) := by
    rw [hr,lt_div_iff₀ ha]; nlinarith only [mul_pos (mul_pos hh he) (sub_pos.mpr htt)]
  refine ⟨by rw [← hg];positivity,?_,hs⟩
  rw [bonus,mul_assoc p h]
  have h1 : p*(h*e) ≤ 1 := (mul_le_of_le_one_left (by positivity) H.hp').trans (ht.le.trans hm)
  exact (mul_le_of_le_one_left (sub_nonneg.mpr ht.le) h1).trans (by linarith [mul_pos hh he])

lemma loss_charge (H : Valid p ℓ) (hh : 1<h) (he : 0<e) (A : Admissible F p ℓ)
    (hf : F.f 0=1) (hd : 0<d) (ho : ∀ i,⟪W i,U i⟫=0)
    (hw : ∀ i,‖W i‖ ≤ e*‖F.g 0‖) :
    (∑ i,F.f (ideal h (F.g 0) (W i))) +bonus p ℓ h e ≤ (d:ℝ)*factorSq p ℓ h e := by
  obtain ⟨α,C,hs,_,hb⟩ := root H hh he
  obtain ⟨z,hz⟩ := residual H C (zero_lt_one.trans hh) he.le hs A hf
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hz (W i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [← hb]
  apply le_trans _ hsum
  have ha := C.pos
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (sum_bracket C hd ho hw z)
  apply mul_le_mul_of_nonneg_left _ C.gap.le
  have he' := A.pl 0
  rw [hf] at he'
  linear_combination e^2*he'

end Relative.OneQuery
end PL01.Family
