import Papers.FanActual
/-! Paper IV. Equivariance under the signed homothety. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)

variable {D β : ℝ}

def mirror (D : ℝ) (P : R2) : R2 := !₂[-D*P 0,D*P 1]
def start (D y : ℝ) : R2 := !₂[1/(1+D),y/(1-D)]
def step (β ℓ : ℝ) (P Q : R2) : R2 := β • (P-Q)-dq ℓ P+dq ℓ Q

lemma repeated (D β ℓ : ℝ) (P Q : R2) :
    step β ℓ (mirror D P) (mirror D Q)=mirror D (step β ℓ P Q) := by
  ext i
  fin_cases i <;> simp [step,mirror,dq] <;> ring

namespace Similar
variable {M : Motion ℓ p K k} (S : M.Similar D)
include S

lemma scale_pen (P : R2) (t : ℝ) :
    M.pen (mirror D P) (D*t)=D^2*M.pen P t := by
  simp [pen,lift,mirror,S.rd,S.cd]
  ring

lemma scale_reg (P : R2) : M.reg (mirror D P)=D^2*M.reg P := by
  obtain ⟨_,H⟩ := S.law
  obtain ⟨u,hu⟩ := (H.exists_arg P).1
  obtain ⟨v,hv⟩ := (H.exists_arg (mirror D P)).1
  have he : M.pen (mirror D P) (D*(v/D))=M.reg (mirror D P) := by
    rw [mul_div_cancel₀ _ S.pos.ne']
    exact hv
  apply le_antisymm
  · rw [← he,S.scale_pen]
    exact mul_le_mul_of_nonneg_left ((H.exists_arg _).2 _) (sq_nonneg _)
  rw [← show M.pen P u=M.reg P from hu,← S.scale_pen]
  exact (H.exists_arg _).2 _

lemma scale_total (P : R2) : M.problem.F (mirror D P) = D^2*M.problem.F P := by
  rw [total,total,S.scale_reg]
  simp [quad,mirror];ring

lemma next_contact (ht : t ∈ M.arg P) : D*t ∈ M.arg (mirror D P) := by
  change M.pen P t=M.reg P at ht
  change M.pen _ _=M.reg _
  rw [S.scale_pen,S.scale_reg,ht]

lemma next_gradient (P : R2) (t : ℝ) :
    M.grad (mirror D P) (D*t)=mirror D (M.grad P t) := by
  ext i;fin_cases i <;> simp [grad,mirror,S.rd] <;> ring

lemma first (β y : ℝ) :
    step β ℓ (start D y) (mirror D (start D y)) = !₂[-(1-β),(β-ℓ)*y] := by
  have hp := S.pos
  have hh := sub_pos.mpr S.small
  ext i
  fin_cases i <;> simp [step,dq,start,mirror] <;> field_simp <;> ring

lemma move (hb : 0<β) (ht : t ∈ M.arg Q) (hi : M.grad Q t=step β ℓ P Q) :
    M.problem.Update β P Q := by
  obtain ⟨_,H⟩ := S.law
  apply Split.Update.of_sub hb.le (mem_univ _) (mem_univ _)
  have he := H.selected ht
  rw [hi,step] at he
  change M.problem.Sub Q (β • (P-Q)-dq ℓ P+dq ℓ Q-dq ℓ Q) at he
  rw [add_sub_cancel_right] at he
  exact he

end Similar

end Motion

end PL01.Family.PG.Fan
