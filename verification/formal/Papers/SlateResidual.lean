import Papers.SlateLinear
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
variable {X Y Z : Jet}

lemma trim_p (S : A.Small) (hx : Valid A X F G) (hy : Valid A Y J K)
    (h : (A.product X.p Y.p).ok=true) (hz : ‖z‖≤1) :
    let I := A.round (matconv A.d F J)
    A.Holds 1 (A.product X.p Y.p).data I ∧
    ‖horner (2*A.d) F z*horner (2*A.d) J z-A.unit*horner (2*A.d) I z‖≤
      ((A.product X.p Y.p).err:ℝ)*A.unit := by
  obtain ⟨hl,hu⟩ := S.rounding (hx.val.times hy.val).safe h
  refine ⟨hl,?_⟩
  rw [Grid.cols,one_mul] at hu
  rw [← horner_mul hx.val.sparse hy.val.sparse,← horner_scale,← horner_sub]
  refine (horner_norm hz _ _).trans ?_
  exact_mod_cast hu

lemma trim_g (S : A.Small) (hx : Valid A X F G) (hy : Valid A Y J K)
    (h : (A.combine X.p Y.p X.g Y.g).ok=true) (hD : Domain A z U) :
    let I := A.round (fun i => matconv A.d F K i+matconv A.d J G i)
    A.Holds A.n (A.combine X.p Y.p X.g Y.g).data I ∧
    ‖horner (2*A.d) F z*rows A.d A.n K z U+horner (2*A.d) J z*rows A.d A.n G z U-
      A.unit*rows A.d A.n I z U‖≤((A.combine X.p Y.p X.g Y.g).err:ℝ)*A.unit := by
  obtain ⟨hl,hu⟩ := S.rounding ((hx.val.times hy.lin).plus (hy.val.times hx.lin)) h
  refine ⟨hl,?_⟩
  rw [← rows_mul hx.val.sparse hy.lin.sparse,← rows_mul hy.val.sparse hx.lin.sparse,
    ← rows_add,← rows_scale,← rows_sub]
  refine (rows_norm hD.1 hD.2 _ _).trans ?_
  exact_mod_cast hu

end PL01.Family.TwoQuery.Slate
