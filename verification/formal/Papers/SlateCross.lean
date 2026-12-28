import Papers.SlateLinear
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
variable {X Y Z : Jet}

def bilinear (A : Grid) (F G J K : ℕ → ℤ) (z : ℂ) (U : ℕ → ℂ) :=
  horner (2*A.d) F z*horner (2*A.d) J z+
    (horner (2*A.d) F z*rows A.d A.n K z U+horner (2*A.d) J z*rows A.d A.n G z U)

lemma cross_bound (hx : Valid A X F G) (hy : Valid A Y J K)
    (hf : ‖(A.unit:ℂ)*f-model A F G z U‖≤X.err) (hg : ‖(A.unit:ℂ)*g-model A J K z U‖≤Y.err)
    (h : Domain A z U) :
    ‖(A.unit:ℂ)^2*(f*g)-bilinear A F G J K z U‖≤A.cross X Y := by
  have hz : ‖(A.unit:ℂ)*f‖≤A.total X := by
    rw [norm_mul,Complex.norm_natCast]
    exact Encloses.bound (X:=X) (f:=f) ⟨F,G,hx,hf⟩ h
  have he : (A.unit:ℂ)^2*(f*g)-bilinear A F G J K z U=
      A.unit*f*(A.unit*g-model A J K z U)+
      model A J K z U*(A.unit*f-model A F G z U)+
      rows A.d A.n G z U*rows A.d A.n K z U := by
    rw [bilinear,model,model]
    ring
  rw [he,Grid.cross]
  push_cast
  apply (norm_add_le ..).trans
  apply add_le_add
  · apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul (model A J K z U)]
    exact add_le_add (mul_le_mul hz hg (norm_nonneg _) (by positivity))
      (mul_le_mul (hy.bound h) hf (norm_nonneg _) (by positivity))
  rw [norm_mul]
  exact mul_le_mul (hx.vg h) (hy.vg h) (norm_nonneg _) (by positivity)

lemma scale_error {r : ℕ} {z w : ℂ} (h : ‖z‖≤r) (hs : ‖w‖≤(p:ℝ)*A.unit)
    {b : ℕ} (he : b=p+(r/A.unit+1)) :
    ‖z+w‖≤(b:ℝ)*A.unit := by
  have hp : r≤(r/A.unit+1)*A.unit := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ r A.up).le
  have hi : (r:ℝ)≤((r/A.unit+1:ℕ):ℝ)*A.unit := by exact_mod_cast hp
  rw [he,Nat.cast_add,add_mul,add_comm ((p:ℝ)*A.unit)]
  exact (norm_add_le ..).trans (add_le_add (h.trans hi) hs)

end PL01.Family.TwoQuery.Slate
