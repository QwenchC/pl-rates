import Papers.SwingShift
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

variable {i j : ℕ} {u : E × ℝ}
lemma onArc (hu : u ∈ (O.C.chain D).block i) :
    ∃ t ∈ Icc (0:ℝ) (O.C.time (r^i)),
      u=(O.C.basePt D i+O.C.Z (O.C.basis D i) (r^i) t,r^i-κ'.a*t) := by
  let P := O.C.arc (O.C.basis D i) (O.C.basePt D i) (pow_pos O.C.rpos i)
  suffices h : u ∈ P.graph by
    obtain ⟨t,ht,h⟩ := h
    exact ⟨t,ht,h.symm⟩
  rcases hu with h|h
  · exact h
  obtain ⟨t,ht,rfl⟩ := h
  change t ∈ Icc (0:ℝ) (O.C.Δ*r^i) at ht
  rw [O.clear,zero_mul,Icc_self,mem_singleton_iff] at ht
  subst t
  rw [← (O.C.seg D i).join]
  exact P.right

lemma samePlane (hu : u ∈ (O.C.chain D).block i) : O.gain D i u=0 := by
  obtain ⟨t,ht,rfl⟩ := O.onArc D hu
  change 2*(score κ' (supportSlope κ' (O.C.basePt D i) (O.C.g (O.C.basis D i) (r^i))) _-
    score κ' (supportSlope κ' (O.C.basePt D i) (O.C.g (O.C.basis D i) (r^i))) (O.C.basePt D i,r^i))=0
  rw [score_diff κ'.ha]
  linarith only [O.C.edge (O.C.basis D i) (pow_pos O.C.rpos i) ht]

lemma onChart (hu : u ∈ (O.C.chain D).block i) :
    ∃ t ∈ Icc (0:ℝ) (O.C.time (r^i)),
      O.X D i u.1= -O.υ (O.C.basis D i) (r^i) t ∧
      O.Y D i u.1= -O.ξ (O.C.basis D i) (r^i) t := by
  obtain ⟨t,ht,rfl⟩ := O.onArc D hu
  refine ⟨t,ht,?_⟩
  simp only [X,Y,add_sub_cancel_left,hor,ver,inner_neg_right,ξ,υ,Pattern.X,neg_neg,and_self]

lemma gainChange (i : ℕ) (u : E × ℝ) :
    O.gain D (i+1) u=O.gain D i u+2*(k κ' d*O.σ*O.mag i)*
      (O.X D (i+1) u.1-O.C.z*O.Y D (i+1) u.1) := by
  have he : 2*⟪(O.C.chain D).q i-(O.C.chain D).q (i+1),u.1-((O.C.chain D).data (i+1)).1⟫=
      2*(k κ' d*O.σ*O.mag i)*(O.X D (i+1) u.1-O.C.z*O.Y D (i+1) u.1) := by
    rw [slopeChange,real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_comm,
      real_inner_comm _ (O.ver D (i+1)),← mul_assoc]
    rfl
  rw [← he]
  have h := O.samePlane D ((O.C.chain D).right i)
  simp only [gain,PL01.Family.score,inner_sub_left,inner_sub_right] at h ⊢
  linarith only [h]

lemma heightOrder {k' : ℕ} (h : i ≤ j) (h' : j ≤ k') (hu : u ∈ (O.C.chain D).block k') :
    O.gain D j u ≤ O.gain D i u := by
  have al : Family.Aligned κ' (O.C.sector D) ((O.C.chain D).data j) u :=
    Family.Aligned.trans κ'.ha ((O.C.chain D).span h') ((O.C.chain D).around hu).1
  have h1 := score_swap (κ:=κ') (al.2 _ ((O.C.chain D).forward_le h))
  have h2 := (O.C.chain D).ahead_vertex h
  unfold gain
  linarith only [h1,h2]


lemma scalePos (i : ℕ) : 0<k κ' d*O.σ*O.mag i := by
  have hk : 0 < k κ' d := by
    have h1 : 0<r-κ'.m*r := by nlinarith only [κ'.hm,O.C.rpos]
    exact pos_of_mul_pos_left (O.eq_a.trans_gt h1)
      (add_nonneg O.he (mul_pos O.spos O.hz).le)
  exact mul_pos (mul_pos hk O.spos) (O.magPos _)

lemma pastScore (hu : u∈(O.C.chain D).block i) :
    O.B*(O.Y D (i+1) u.1)^2 ≤ O.gain D (i+1) u ∧
    (0 < O.Y D (i+1) u.1 → O.C.z*O.Y D (i+1) u.1 < O.X D (i+1) u.1) := by
  obtain ⟨t,ht,hx,hy⟩ := O.onChart D hu
  have hw := pow_pos O.C.rpos i
  have hb : O.curv (r^i)*(O.Y D (i+1) u.1)^2 ≤
      2*(O.X D (i+1) u.1-O.C.z*O.Y D (i+1) u.1) := by
    rw [(O.exchange D i u.1).1,(O.exchange D i u.1).2,hx,hy,mag]
    have h := O.bBend (O.C.basis D i) hw ht
    unfold μ ν at h
    linarith only [h]
  constructor
  · rw [O.gainChange,O.samePlane D hu,← O.B_alt hw]
    unfold mag
    have hp := mul_le_mul_of_nonneg_left hb (O.scalePos i).le
    unfold mag at hp
    linarith only [hp]
  · intro h
    linarith only [hb,mul_pos (O.curv_pos hw) (sq_pos_of_pos h)]

end Orbit

end Relative.ScalePath
end PL01.Family
