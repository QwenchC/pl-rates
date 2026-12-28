import Papers.SlateResidual
import Papers.SlateCross
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
variable {X Y Z : Jet}

lemma Correct.mul (S : A.Small) (hd : Domain A z U) (hx : Correct A z U X f)
    (hy : Correct A z U Y g) : Correct A z U (A.mul X Y) (f*g) := by
  intro h
  simp only [Grid.mul,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx',hy'⟩,hp⟩,hq⟩ := h
  obtain ⟨F,G,hF,hf⟩ := hx hx'
  obtain ⟨J,K,hJ,hg⟩ := hy hy'
  obtain ⟨h₁,e₁⟩ := trim_p S hF hJ hp hd.1
  obtain ⟨h₂,e₂⟩ := trim_g S hF hJ hq hd
  let Y₀ := A.round (matconv A.d F J)
  let Y₁ := A.round (fun i => matconv A.d F K i+matconv A.d J G i)
  refine ⟨Y₀,Y₁,⟨h₁,h₂⟩,?_⟩
  have h₀ := cross_bound hF hJ hf hg hd
  have hR : ‖bilinear A F G J K z U-A.unit*model A Y₀ Y₁ z U‖≤
      (((A.product X.p Y.p).err+(A.combine X.p Y.p X.g Y.g).err:ℕ):ℝ)*A.unit := by
    rw [bilinear,model,mul_add,add_sub_add_comm,Nat.cast_add,add_mul]
    exact (norm_add_le ..).trans (add_le_add e₁ e₂)
  have he := scale_error (A:=A) (b:=(A.mul X Y).err) h₀ hR rfl
  rw [show (A.unit:ℂ)^2*(f*g)-bilinear A F G J K z U+
       (bilinear A F G J K z U-A.unit*model A Y₀ Y₁ z U)=
       (A.unit*(f*g)-model A Y₀ Y₁ z U)*A.unit by ring,norm_mul,Complex.norm_natCast] at he
  exact le_of_mul_le_mul_right he A.up_real

end PL01.Family.TwoQuery.Slate
