import Papers.RoofHeight
import Papers.Trim
import Papers.RoofOutput
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many

namespace Chamber
variable (C : Chamber E ξ R)

lemma unchanged (L : free C.Pᗮ) (w : E) :
    C.P.starProjection (act (L:Rot E) w)=C.P.starProjection w := by
  have h1 := starProjection_add_starProjection_orthogonal (K:=C.P) (act (L:Rot E) w)
  have h2 := congrArg (act (L:Rot E)) (starProjection_add_starProjection_orthogonal (K:=C.P) w)
  rw [comm_proj L] at h1
  rw [map_add,free_fixed L (by rw [orthogonal_orthogonal];exact proj_mem _ _)] at h2
  exact add_right_cancel (h1.trans h2.symm)

lemma invariant (L : free C.Pᗮ) (w : E) (b : ℝ) :
    (act (L:Rot E) w,b) ∈ C.points ↔ (w,b) ∈ C.points := by
  simp only [points,mem_ofPred_eq,C.unchanged L,LinearIsometryEquiv.norm_map]

lemma lift (L : free C.Pᗮ) (x : E) :
    C.opt (act (L:Rot E) x)=(act (L:Rot E) (C.opt x).1,(C.opt x).2) := by
  apply (C.touched _ _).1
  · exact (C.invariant L _ _).mpr (C.mem x)
  apply touch_iff.mpr
  rintro ⟨w,t⟩ hw
  obtain ⟨v,rfl⟩ := (act (L:Rot E)).surjective w
  have h := touch_iff.mp (C.support x) _ ((C.invariant L _ _).mp hw)
  simp only [←map_sub,LinearIsometryEquiv.inner_map_map]
  exact h

lemma equiv (L : free C.Pᗮ) (x : E) :
    C.fn.f (act (L:Rot E) x)=C.fn.f x ∧
      C.fn.g (act (L:Rot E) x)=act (L:Rot E) (C.fn.g x) := by
  simp only [C.val,C.grad,C.lift L,←map_sub,LinearIsometryEquiv.norm_map,and_self]

end Chamber

end PL01.Family.Oracle.Ill.Roof
