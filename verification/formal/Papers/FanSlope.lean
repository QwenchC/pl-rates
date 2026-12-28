import Papers.FanPair
/-! Paper IV. Evaluating the PL residual at an active slope. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)


def center (t : ℝ) : R2 := !₂[M.X t,M.U t]
def quad (P : R2) := ((P 0)^2+ℓ*(P 1)^2)/2
def lift (t : ℝ) (P : R2) := M.R t*P 0+(1-p)*k*t*P 1
def bias (t : ℝ) := quad (ℓ:=ℓ) (M.center t)+M.lift t (M.center t)-
  ‖M.grad (M.center t) t‖^2/(2*p)
def line (P : R2) (t : ℝ) := quad (ℓ:=ℓ) P+M.lift t P-M.bias t

lemma coord (t : ℝ) : k*(ℓ*M.U t+(1-p)*k*t)=M.W t := by
  have ht : k*M.U t=M.T t+theta (M.angle t) (M.rad t)*M.W t :=
    mul_div_cancel₀ _ M.hk.ne'
  linear_combination ℓ*ht+M.height t+
    M.W t*(theta_cancel (M.small t).pos (M.small t).sq)+t*M.eqn

lemma contact (t : ℝ) :
    ‖M.grad (M.center t) t‖^2=2*p*M.line (M.center t) t := by
  rw [line,bias,sub_sub_cancel,mul_div_cancel₀ _ (by have := M.hp;positivity)]

lemma change (P : R2) (t : ℝ) :
    ‖M.grad P t‖^2-2*p*M.line P t =
      (1-p)*(M.disp P t)^2 + 2*(1-p)*(M.X t+M.R t)*M.disp P t +
      (ℓ-p)*(ℓ*(P 1-M.U t)^2+2*(ℓ*M.U t+(1-p)*k*t)*(P 1-M.U t)) := by
  have h := M.contact t
  rw [norm2,line,quad,lift] at h ⊢
  simp only [grad,center,disp,Fin.isValue] at h ⊢
  simp at h ⊢
  linear_combination h

lemma slack (hs : M.stationary P t) :
    ‖M.grad P t‖^2-2*p*M.line P t = (1-p)*(M.loss P t)^2 := by
  rw [M.change,loss,mul_pow,sq_abs,(M.small t).sq,
    show ℓ-p= -(1-p)*k^2 by linarith [M.eqn]]
  have hh : k*(P 1-M.U t) = M.angle t*M.disp P t := hs
  have h1 : M.X t+M.R t=M.angle t*M.W t := sub_add_cancel _ _
  rw [h1]
  have he : k^2*(P 1-M.U t)^2=M.angle t^2*M.disp P t^2 := by
    rw [← mul_pow,hh,mul_pow]
  linear_combination -(1-p)*ℓ*he-2*(1-p)*k*(P 1-M.U t)*(M.coord t)
    - 2*(1-p)*M.W t*hh

end Motion

end PL01.Family.PG.Fan
