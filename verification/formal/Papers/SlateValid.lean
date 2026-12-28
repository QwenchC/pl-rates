import Papers.SlateEvaluate
import Papers.SlateJet
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}
variable {X Y Z : Jet}

structure Valid (A : Grid) (X : Jet) (F G : ℕ → ℤ) : Prop where
  val : A.Holds 1 X.p F
  lin : A.Holds A.n X.g G

def Encloses (A : Grid) (z : ℂ) (U : ℕ → ℂ) (X : Jet) (f : ℂ) : Prop :=
  ∃ F G, Valid A X F G ∧ ‖(A.unit:ℂ)*f-model A F G z U‖≤(X.err:ℝ)
def Correct (A : Grid) (z : ℂ) (U : ℕ → ℂ) (X : Jet) (f : ℂ) :=
  X.ok=true → Encloses A z U X f

namespace Valid
variable (H : Valid A X F G)
include H
lemma val_eq : A.valSize X=taxi (2*A.d) F := by
  rw [Grid.valSize,H.val.mag,Grid.cols,one_mul]
lemma lin_eq : A.linSize X=taxi (A.n*(2*A.d)) G := H.lin.mag
lemma vp (hz : ‖z‖≤1) : ‖horner (2*A.d) F z‖≤(A.valSize X:ℝ) := by
  rw [H.val_eq];exact horner_norm hz _ _
lemma vg (h : Domain A z U) : ‖rows A.d A.n G z U‖≤(A.linSize X:ℝ) := by
  rw [H.lin_eq];exact rows_norm h.1 h.2 _ _
lemma bound (h : Domain A z U) : ‖model A F G z U‖≤(A.valSize X:ℝ)+A.linSize X :=
  (norm_add_le ..).trans (add_le_add (H.vp h.1) (H.vg h))
end Valid

lemma Grid.up (A : Grid) : 0<A.unit := radix_pos _
lemma Grid.up_real (A : Grid) : (0:ℝ)<A.unit := by exact_mod_cast A.up
lemma Encloses.bound (H : Encloses A z U X f) (h : Domain A z U) :
    (A.unit:ℝ)*‖f‖≤(A.total X:ℝ) := by
  obtain ⟨F,G,hs,he⟩ := H
  rw [← Complex.norm_natCast A.unit,← norm_mul]
  have h₀ := norm_sub_norm_le ((A.unit:ℂ)*f) (model A F G z U)
  rw [Grid.total,Nat.cast_add,Nat.cast_add]
  linarith [hs.bound h]
lemma seed_ok (H : A.Small) (p g e : ℕ) :
    Valid A (A.seed p g e) (A.data 1 p) (A.data A.n g) :=
  ⟨H.load H.single _,H.load H.length _⟩
lemma base_ok (H : A.Small) (p e : ℕ) :
    Valid A (A.base p e) (A.data 1 p) (fun _ => 0) :=
  ⟨H.load H.single _,Grid.zero H.length⟩

end PL01.Family.TwoQuery.Slate
