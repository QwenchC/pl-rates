import Papers.ForceNear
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

theorem impossible_pair (hi : 1<O.Xi) (hI : Ioi 0⊆I) (U : Admissible F p ℓ)
    (hx : 0<F.f x) (M : Closest F e I x y) (M' : Move F e I y y₂)
    (hy : F.f y=factorSq p ℓ h e*F.f x)
    (hu : F.f y₂=factorSq p ℓ h e*F.f y) : False := by
  obtain ⟨V,hV,h1,h2⟩ := force_near H O U hx (hI O.pos) M hy
  obtain ⟨W,hw,_,hs⟩ := M'
  have hy' : 0<F.f y := hy.symm ▸ mul_pos (rate_pos H O.he O.he' h) hx
  have hu' : F.f (y-h • W)=factorSq p ℓ h e*F.f y :=
    (line_upper H.valid O.he U hw le_rfl).antisymm (hu.symm.trans_le (hs h (hI O.pos)))
  obtain ⟨G,T⟩ := lift_first H O U hx hV hy
  obtain ⟨G₁,R⟩ := lift_first H O U hy' ((step_iff F.g O.he).mpr ⟨W,hw,rfl⟩) hu'
  have J := lift_turn H O (copy_lift (shifting H O) T R)
  have hl : Strong F (param H).lower := by rw [param_lower];exact U.lower
  obtain ⟨t,ht,hlt⟩ := O.escape T (lift_turn H O T) J hl h1 hi
  exact hlt.not_ge (h2 t (hI (O.pos.trans ht)))

theorem two_strict (hi : 1<O.Xi) (hI : Ioi 0⊆I) (U : Admissible F p ℓ)
    (hx : 0<F.f x) (M : Closest F e I x y) (M' : Move F e I y y₂) :
    F.f y₂<factorSq p ℓ h e^2*F.f x := by
  have hu := normal H.valid O.he (hI O.pos) U (near_move M)
  have hv := normal H.valid O.he (hI O.pos) U M'
  have hp := rate_pos H O.he O.he' h
  rw [sq,mul_assoc]
  rcases hu.eq_or_lt with h1|h1
  · rw [← h1]
    exact hv.lt_of_ne (impossible_pair H O hi hI U hx M M' h1)
  exact hv.trans_lt (mul_lt_mul_of_pos_left h1 hp)

theorem chain_strict (hi : 1<O.Xi) (hI : Ioi 0⊆I) (U : Admissible F p ℓ)
    (hx : 0<F.f (X 0)) (M : Closest F e I (X 0) (X 1))
    (hN : 2≤N) (S : ∀ i<N,Move F e I (X i) (X (i+1))) :
    F.f (X N)<factorSq p ℓ h e^N*F.f (X 0) := by
  induction N,hN using Nat.le_induction with
  | base => exact two_strict H O hi hI U hx M (S 1 (by decide))
  | succ n hn ih =>
    rw [pow_succ',mul_assoc]
    exact (normal H.valid O.he (hI O.pos) U (S n (Nat.lt_succ_self n))).trans_lt
      (mul_lt_mul_of_pos_left (ih fun i hi => S i (Nat.lt_succ_of_lt hi)) (rate_pos H O.he O.he' h))

end Relative.Search
end PL01.Family
