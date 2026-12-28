import Papers.XiObstruction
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
variable {p ℓ e h t r a b z d q u v w η α : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F G G₁ : Smooth E} {x y y₂ V : E} {N : ℕ} {X : ℕ → E}

open ScalePath Saturated Choice

variable (H : Interior p ℓ) (O : Orbit (param H) κ' b d (amplitude p ℓ h e) h e)
include O

theorem strict_single (hi : 1<O.Xi) (hI : Ioi 0⊆I) (U : Admissible F p ℓ)
    (hx : 0<F.f (X 0)) (hN : 2≤N)
    (S : ∀ i<N,Single F e I (X i) (X (i+1))) :
    F.f (X N)<factorSq p ℓ h e^N*F.f (X 0) := by
  have hS := S 0 (by omega)
  have hm := (normal H.valid O.he (hI O.pos) U hS.move).trans_lt (drops H O hx)
  exact chain_strict H O hi hI U hx (hS.near hm) hN (fun i hi => (S i hi).move)

theorem criterion (hl : ℓ<0) (hI : Ioi 0⊆I) :
    All Plane p ℓ e (factorSq p ℓ h e) I ↔ O.Xi≤1 := by
  have hm : 0<(param H).m := div_pos (neg_pos.mpr hl) (sub_pos.mpr (H.hl'.trans H.hp'))
  refine ⟨?_,all_unique H O.he O hm (hI O.pos)⟩
  rintro ⟨F,X,U,hx,S,hv⟩
  exact le_of_not_gt (fun hi => (strict_single H O hi hI U hx (N:=2) le_rfl
    (fun i _ => S i)).ne (hv 2))

theorem criterion_finite (hl : ℓ<0) (hI : Ioi 0⊆I) (hN : 2≤N) :
    factorSq p ℓ h e^N∈costs p ℓ e N I true ↔ O.Xi≤1 := by
  refine ⟨?_,fun hx => mem ((criterion H O hl hI).mpr hx) N true⟩
  rintro ⟨E,_,_,_,F,X,U,hx,S,hv⟩
  exact le_of_not_gt fun hi =>
    (strict_single H O hi hI U hx hN (fun i hi => (S i hi).2 rfl)).ne
      ((eq_div_iff hx.ne').mp hv).symm

end Relative.Search
end PL01.Family
