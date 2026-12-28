import Papers.SlateValid
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
variable {X Y Z : Jet}

lemma horner_add (d : ℕ) (F G : ℕ → ℤ) (z : ℂ) :
    horner d (fun i => F i+G i) z=horner d F z+horner d G z := by
  simp only [horner,Int.cast_add,add_mul,sum_add_distrib]
lemma rows_add (d n : ℕ) (F G : ℕ → ℤ) (z : ℂ) (U : ℕ → ℂ) :
    rows d n (fun i => F i+G i) z U=rows d n F z U+rows d n G z U := by
  simp only [rows,row,horner,Int.cast_add,add_mul,mul_add,sum_add_distrib]
lemma model_add (A : Grid) (F G J K : ℕ → ℤ) (z : ℂ) (U : ℕ → ℂ) :
    model A (fun i => F i+J i) (fun i => G i+K i) z U=
      model A F G z U+model A J K z U := by
  rw [model,model,model,horner_add,rows_add]
  ring
lemma Correct.add (H : Correct A z U X f) (M : Correct A z U Y g) :
    Correct A z U (A.add X Y) (f+g) := by
  intro h
  simp only [Grid.add,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx,hy⟩,hp⟩,hq⟩ := h
  obtain ⟨F,G,hF,hf⟩ := H hx
  obtain ⟨J,K,hJ,hg⟩ := M hy
  refine ⟨_,_,⟨hF.val.plus hJ.val hp,hF.lin.plus hJ.lin hq⟩,?_⟩
  rw [model_add,show (A.unit:ℂ)*(f+g)-(model A F G z U+model A J K z U)=
    (A.unit*f-model A F G z U)+(A.unit*g-model A J K z U) by ring]
  change _≤((X.err+Y.err:ℕ):ℝ)
  rw [Nat.cast_add]
  exact (norm_add_le ..).trans (add_le_add hf hg)

lemma horner_sub (d : ℕ) (F G : ℕ → ℤ) (z : ℂ) :
    horner d (fun i => F i-G i) z=horner d F z-horner d G z := by
  simp only [horner,Int.cast_sub,sub_mul,sum_sub_distrib]
lemma rows_sub (d n : ℕ) (F G : ℕ → ℤ) (z : ℂ) (U : ℕ → ℂ) :
    rows d n (fun i => F i-G i) z U=rows d n F z U-rows d n G z U := by
  simp only [rows,row,horner,Int.cast_sub,sub_mul,mul_sub,sum_sub_distrib]
lemma model_sub (A : Grid) (F G J K : ℕ → ℤ) (z : ℂ) (U : ℕ → ℂ) :
    model A (fun i => F i-J i) (fun i => G i-K i) z U=
      model A F G z U-model A J K z U := by
  rw [model,model,model,horner_sub,rows_sub]
  ring
lemma Correct.sub (H : Correct A z U X f) (M : Correct A z U Y g) :
    Correct A z U (A.sub X Y) (f-g) := by
  intro h
  simp only [Grid.sub,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx,hy⟩,hp⟩,hq⟩ := h
  obtain ⟨F,G,hF,hf⟩ := H hx
  obtain ⟨J,K,hJ,hg⟩ := M hy
  refine ⟨_,_,⟨hF.val.minus hJ.val hp,hF.lin.minus hJ.lin hq⟩,?_⟩
  rw [model_sub,show (A.unit:ℂ)*(f-g)-(model A F G z U-model A J K z U)=
    (A.unit*f-model A F G z U)-(A.unit*g-model A J K z U) by ring]
  change _≤((X.err+Y.err:ℕ):ℝ)
  rw [Nat.cast_add]
  exact (norm_sub_le ..).trans (add_le_add hf hg)

lemma horner_scale (d s : ℕ) (F : ℕ → ℤ) (z : ℂ) :
    horner d (fun i => s*F i) z=s*horner d F z := by
  simp only [horner,Int.cast_mul,Int.cast_natCast,mul_sum,mul_assoc]
lemma rows_scale (d n s : ℕ) (F : ℕ → ℤ) (z : ℂ) (U : ℕ → ℂ) :
    rows d n (fun i => s*F i) z U=s*rows d n F z U := by
  rw [rows,rows,mul_sum]
  exact sum_congr rfl fun i _ => by
    change U i*horner (2*d) (fun j => s*row d F i j) z=_
    rw [horner_scale];ring

end PL01.Family.TwoQuery.Slate
