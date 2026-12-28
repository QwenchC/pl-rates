import Papers.SlateNumber
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Jet}

lemma single_row (hk : 0<k) (i j t : ℕ) (ht : t<k) :
    j*k+t=i*k ↔ j=i ∧ t=0 := by
  refine ⟨fun he => ?_,by rintro ⟨rfl,rfl⟩;simp⟩
  have h := row_div j k t ht
  rw [he,Nat.mul_div_cancel _ hk] at h
  exact ⟨h.symm,by rw [h] at he;omega⟩
lemma single_rows (hd : 0<2*d) (hi : i< n) (x : ℕ) (z : ℂ) (U : ℕ → ℂ) :
    rows d n (single (i*(2*d)) x) z U=(x:ℂ)*U i := by
  rw [rows,sum_eq_single_of_mem i (mem_range.mpr hi)]
  · have h : horner (2*d) (row d (single (i*(2*d)) x) i) z=horner (2*d) (single 0 x) z := by
      apply horner_congr
      intro t ht
      simp only [row,single,single_row hd i i t ht,true_and]
    rw [h,horner_single hd,pow_zero,mul_one,mul_comm]
  intro j hj he
  have h : horner (2*d) (row d (single (i*(2*d)) x) j) z=horner (2*d) (fun _ => 0) z := by
    apply horner_congr
    intro t ht
    simp [row,single,single_row hd i j t ht,he]
  rw [h,horner_zero,mul_zero]
lemma Grid.Small.axis (S : A.Small) (z : ℂ) (U : ℕ → ℂ) (i : ℕ) :
    Correct A z U (A.axis i) (U i) := by
  intro h
  obtain ⟨hi,hb⟩ := of_decide_eq_true (show decide (i<A.n ∧ A.unit<radix 192)=true from h)
  have h₀ := Grid.hold_pulse S.length (Nat.mul_lt_mul_of_pos_right hi S.len)
    (by rw [Nat.mul_mod_left];exact S.deg) hb
  refine ⟨_,_,⟨Grid.zero S.single,h₀⟩,?_⟩
  rw [model,horner_zero,single_rows S.len hi,zero_add,sub_self,norm_zero];positivity

end PL01.Family.TwoQuery.Slate
