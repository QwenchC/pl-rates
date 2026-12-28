import Papers.SwingUnique
import Papers.SearchSup
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Search
variable {p ℓ e h k t r a b z d q u v w η : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F : Smooth E} {x y V : E} {N : ℕ} {X : ℕ → E}

open ScalePath

theorem all_unique (H : Interior p ℓ) (he : 0≤e)
    (O : Orbit (param H) κ' b d (amplitude p ℓ h e) h e)
    (hm : 0<(param H).m) (hh : h∈I) (hXi : O.Xi≤1) :
    All Plane p ℓ e (factorSq p ℓ h e) I := by
  apply via_orbit H he O hh
  intro i t ht
  rw [O.facing,smul_smul,← (O.hit axes (i+1)).2] at ht
  rw [O.facing,smul_smul]
  by_cases hz : t*(O.σ*O.mag i)=0
  · rw [hz,zero_smul,add_zero]
  exact False.elim ((O.unique axes hm hXi (i+1) hz).not_ge ht)

end Relative.Search
end PL01.Family
