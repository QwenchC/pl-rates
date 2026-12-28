import Papers.FanPositive
import Papers.Summit
/-! Paper IV. The actual split, defined by a supremum on the full plane. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)


def dq (ℓ : ℝ) (P : R2) : R2 := !₂[P 0,ℓ*P 1]

lemma quad_id (P Q : R2) :
    quad (ℓ:=ℓ) P+⟪dq ℓ P,Q-P⟫+quad (ℓ:=ℓ) (Q-P)=quad (ℓ:=ℓ) Q := by
  rw [dot]
  simp [quad,dq]
  ring

lemma low_quad (h : ℓ≤1) (P Q : R2) :
    quad (ℓ:=ℓ) P+⟪dq ℓ P,Q-P⟫+ℓ/2*‖Q-P‖^2 ≤ quad (ℓ:=ℓ) Q := by
  rw [← quad_id P Q,norm2]
  unfold quad
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ((Q-P) 0))]

lemma lip_dq (h : |ℓ| ≤ 1) (P Q : R2) : ‖dq ℓ P-dq ℓ Q‖ ≤ ‖P-Q‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm2,norm2]
  change _ + (ℓ*P 1-ℓ*Q 1)^2 ≤ _
  rw [← mul_sub,mul_pow,← sq_abs ℓ]
  exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _)
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2))

def smooth (H : Curvature ℓ K) : Smooth R2 where
  f := quad (ℓ:=ℓ)
  g := dq ℓ
  lip := lip_dq (abs_le.mpr ⟨H.low,H.high.le⟩)
  grad P := by
    apply grad_of_lower (c:=1/2) (L:=1) (by norm_num) one_pos
      (by simpa only [one_mul] using lip_dq (abs_le.mpr ⟨H.low,H.high.le⟩)) _ P
    intro z u
    have h := low_quad H.high.le z (z+u)
    rw [add_sub_cancel_left] at h
    linarith only [h,mul_le_mul_of_nonneg_right H.low (sq_nonneg ‖u‖)]

def pen (P : R2) (t : ℝ) := M.lift t P-M.bias t
def reg (P : R2) := sSup (range (M.pen P))
def problem : Split R2 := ⟨smooth M.curve,univ,M.reg⟩
def arg (P : R2) := {t : ℝ | M.pen P t=M.reg P}
def slopes (P : R2) := M.grad P '' M.arg P

lemma total (P : R2) : M.problem.F P=quad (ℓ:=ℓ) P+M.reg P := rfl

lemma expand (P Q : R2) (t : ℝ) :
    M.line Q t = M.line P t+⟪Q-P,M.grad P t⟫+quad (ℓ:=ℓ) (Q-P) := by
  rw [dot]
  simp [line,quad,lift,grad];ring

lemma perturb (P d : R2) (s t : ℝ) :
    M.line (P+s • d) t=M.line P t+s*⟪d,M.grad P t⟫+s^2*quad (ℓ:=ℓ) d := by
  rw [M.expand P,add_sub_cancel_left,real_inner_smul_left]
  simp [quad];ring

lemma slope_cont (P : R2) : Continuous (M.grad P) := by
  unfold grad
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  have hc := M.rc
  exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop

lemma pen_cont (hc : Continuous M.bias) (P : R2) : Continuous (M.pen P) := by
  have := M.rc
  unfold pen lift;fun_prop

lemma line_cont (hc : Continuous M.bias) (P : R2) : Continuous (M.line P) := by
  have := M.rc
  unfold line lift;fun_prop

end Motion

end PL01.Family.PG.Fan
