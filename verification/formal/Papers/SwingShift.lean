import Papers.SwingAxes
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

lemma flip2 (i : ℕ) : O.C.basis D (i+2)=O.C.basis D i := by
  rw [Pattern.basis,Pattern.basis,Pattern.nextAxes,Pattern.nextAxes,Axes.flip_flip]
lemma invV (i : ℕ) : O.ver D i=e • O.ver D (i+1)+O.σ • O.hor D (i+1) := by
  rw [← O.verSucc D (i+1),ver,ver,O.flip2]
lemma invH (i : ℕ) : O.hor D i=O.σ • O.ver D (i+1)-e • O.hor D (i+1) := by
  rw [← O.horSucc D (i+1),hor,hor,O.flip2]

lemma exchange (i : ℕ) (p : E) :
    O.X D (i+1) p=O.σ*O.Y D i p-e*O.X D i p+d*O.σ*O.mag i ∧
    O.Y D (i+1) p=O.σ*O.X D i p+e*O.Y D i p+(r+e*d)*O.mag i := by
  have he : p-O.C.basePt D (i+1)=p-O.C.basePt D i-(O.C.basePt D (i+1)-O.C.basePt D i) := by abel
  have h0 : ⟪O.ver D i,O.hor D (i+1)⟫=O.σ := by
    rw [O.invV D i,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm,O.hv,real_inner_self_eq_norm_sq,O.horN];ring
  have h1 : ⟪O.ver D i,O.ver D (i+1)⟫=e := by
    rw [O.invV D i,inner_add_left,real_inner_smul_left,real_inner_smul_left,O.hv,
      real_inner_self_eq_norm_sq,O.verN];ring
  have h2 : ⟪O.ver D (i+1),O.hor D (i+1)⟫=0 := by rw [real_inner_comm,O.hv]
  unfold X Y
  simp only [he,O.jump,inner_sub_left,real_inner_smul_left,h0,h1,h2,
    real_inner_self_eq_norm_sq,O.verN,O.magSucc]
  simp only [O.horSucc,O.verSucc,inner_sub_right,inner_add_right,real_inner_smul_right]
  constructor <;> ring

lemma twice (i : ℕ) (p : E) :
    O.X D (i+2) p=O.X D i p+r*O.σ*O.mag i+d*O.σ*O.mag (i+1) ∧
    O.Y D (i+2) p=O.Y D i p+(d+e*r)*O.mag i+(r+e*d)*O.mag (i+1) := by
  rw [(O.exchange D (i+1) p).1,(O.exchange D (i+1) p).2,(O.exchange D i p).1,(O.exchange D i p).2]
  constructor
  · linear_combination (O.X D i p)*O.sumsq
  linear_combination (O.Y D i p+d*O.mag i)*O.sumsq

lemma step_balance (i : ℕ) (p : E) :
    O.δ D i p=(O.c*O.σ+e)*O.X D (i+1) p+(O.c*e-O.σ)*O.Y D (i+1) p := by
  have he := div_mul_cancel₀ (r*O.σ) O.α_pos.ne'
  change O.c*(d+e*r)=_ at he
  rw [δ,deficit,(O.exchange D i p).1,(O.exchange D i p).2]
  linear_combination (O.X D i p-O.c*O.Y D i p-O.c*d*O.mag i)*O.sumsq - (O.mag i)*he

lemma slopeChange (i : ℕ) :
    (O.C.chain D).q i-(O.C.chain D).q (i+1)=
      (k κ' d*O.σ*O.mag i) • (O.hor D (i+1)-O.C.z • O.ver D (i+1)) := by
  have hv : O.C.basePt D (i+1)=_ := eq_add_of_sub_eq (O.jump D i)
  have hg := O.eq_a
  change supportSlope κ' (O.C.basePt D i) (O.C.gradAt D i)-
    supportSlope κ' (O.C.basePt D (i+1)) (O.C.gradAt D (i+1))=_
  rw [supportSlope,supportSlope,O.grad_coord,O.grad_coord,hv,O.invV D i,O.magSucc]
  unfold k at hg ⊢
  match_scalars <;> first | ring1 | linarith only [congrArg (fun t => t*O.mag i) hg]

end Orbit

end Relative.ScalePath
end PL01.Family
