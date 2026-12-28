import Papers.ScaledRelief
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

open Ties
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma read_ne (i : ℕ) : O.reading D i≠0 := by
  have h1 : 0<1-e^2 := by nlinarith only [O.he,O.he']
  have hg : 0<‖O.grad D i‖ := O.C.grad_norm_pos D i
  intro hn
  have h0 := (O.speed D i).symm
  rw [hn,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h0
  exact (mul_pos h1 (sq_pos_of_pos hg)).ne' h0

lemma cutoff (hm : 0<κ.m) : ∃ B,
    Template (O.tail D 1).trace.lift (O.tail D 1).endPt (O.point D 0)
      B κ.p h (r^2) (O.reading D 0) e := by
  let S := O.tail D 1
  let G := O.finite D 1
  let x := O.point D 0
  let V := O.reading D 0
  obtain ⟨B,hb⟩ := compact_cloud S hm
  have hx : G.f x=O.val 0 := (O.finite_hit D (Nat.zero_le 1)).2
  have he : probe V h x=O.point D 1 := (O.next D 0).symm
  have hv : O.val 1=r^2*G.f x := by rw [hx,O.cost 1,pow_one]
  refine ⟨B,hb,?_,S.trace.objective_pl,?_,Ties.near S,fun _ hy hy' => O.scaled_contact D hm hy hy'⟩
  · have hr := O.C.rpos
    have hq : r^2∈Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos hr,by nlinarith only [hr,O.C.rlt]⟩
    refine ⟨⟨κ.pl_pos,κ.pl_lt⟩,O.pos,hq,?_,fun _ => hb.global_bound,?_,?_,?_,?_,O.read_ne D 0,?_⟩
    · exact (O.positive 0).trans_eq hx.symm
    · change 2*G.f x<_
      rw [hx]
      exact O.strict_point D (Nat.zero_le 1) hb
    · change 2*(r^2*G.f x)<‖probe V h x-S.endPt‖^2
      rw [← hv,he]
      exact O.strict_point D (le_refl 1) hb
    · change G.f (probe V h x)=r^2*G.f x
      rw [he]
      exact (O.finite_hit D (le_refl 1)).2.trans hv
    · intro t
      have hu := O.cut_support D 1 (probe V t x)
      rw [show probe V t x-O.point D 1=(h-t) • O.reading D 0 by
        rw [← he];unfold probe V;module,real_inner_smul_right,O.orth,mul_zero,add_zero,hv] at hu
      exact hu
    change ‖V-G.g x‖≤e*‖G.g x‖
    have hg : G.g x=O.grad D 0 := (O.finite_hit D (Nat.zero_le 1)).1
    rw [hg];exact (O.error D 0).le
  intro y hy
  exact (mul_pos (half_pos κ.pl_pos) (sq_pos_of_pos (norm_sub_pos_iff.mpr hy))).trans_le (S.growth y)

include O in
theorem window (hm : 0<κ.m) (hl : κ.lower∈Ico (-1:ℝ) 0) :
    Nonempty (Window κ.p κ.lower h (r^2) e) := by
  obtain ⟨B,hb⟩ := O.cutoff axes hm
  obtain ⟨F,J,c,σ,R,hD⟩ := match_models hb
  exact Ties.window hD hl

end Orbit

end Relative.ScalePath
end PL01.Family
