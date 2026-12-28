import Papers.LoomShift
import Papers.LoomCross
import Papers.ShoalStability
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}

def reply (k : ℕ) (B : Slot N) (V O : Mat N) (t : ℝ) :=
  panel k (perturb B V t) (answer B V O t)
def response (k : ℕ) (B : Slot N) (V O : Mat N) (t : ℝ) : Panel N :=
  (strain B V O t,changeGap k B V O t)

lemma reply_diff (hk : k≤N) (B : Slot N) (V O : Mat N) (t : ℝ) :
    reply k B V O t-issue k B=t • response k B V O t := by
  rw [reply,issue,panel,panel,gap_slide hk]
  simp [answer,response]

lemma reply_clean (k : ℕ) (B : Slot N) (V O : Mat N) (t : ℝ) : Clean k (reply k B V O t) :=
  ⟨answer_symm _ _ _ _,gap_pin _ _ _⟩

lemma Point.shortfall (K : Point k δ B A) (hk : k<N) (hv : triangular V)
    (ho : triangular O) (t : ℝ) :
    earn B*(A.t^2/2-Saddle.bound δ A (reply k B V O t).1 (reply k B V O t).2)=
      t^2*lowerProd V (column k δ B A (strain B V O t)) := by
  have h₁ := K.cross hk V _ (strain_symm B V O t) t
  change remainder k δ B A (perturb B V t) (answer B V O t)=_ at h₁
  rw [remainder,tariff,debit_reply B V O t hk.le,same_score (by omega) hv ho,
    K.score hk.le] at h₁
  rw [←K.height]
  change _ * (_-Saddle.bound δ A (answer B V O t) (gap k (perturb B V t) (answer B V O t)))=_
  rw [←h₁]
  unfold earn
  ring

lemma curve_scale (t : ℝ) (M : Mat N) : curve (t • M)=t^2*curve M := by
  have h (p : Ix N) : act (t • M) (share N) p=t*act M (share N) p := by
    simp only [act,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
  rw [curve,curve,mul_sum]
  exact sum_congr rfl fun i _ => by rw [h];ring

def debtQ (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (V O : Mat N) (t ε : ℝ) :=
  lowerProd V (column k δ B A (strain B V O t))+
    earn B*(2*curve (strain B V O t)+ε*‖response k B V O t‖^2)

lemma Point.central (K : Point k δ B A) (hk : k<N) (hv : triangular V) (ho : triangular O)
    (f t ε : ℝ)
    (hm : Saddle.bound δ A (reply k B V O t).1 (reply k B V O t).2-f≤
      2*curve ((reply k B V O t).1-matrix B)+ε*‖reply k B V O t-issue k B‖^2) :
    earn B*(A.t^2/2-f) ≤ t^2*debtQ k δ B A V O t ε := by
  have e : (reply k B V O t).1-matrix B=t • strain B V O t := by
    simp [reply,panel,answer]
  rw [reply_diff hk.le,e,curve_scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hm
  have hq := K.earn_pos
  rw [debtQ]
  linear_combination earn B*hm+K.shortfall hk hv ho t

end PL01.Family.Coin.Fixed.Core.Star
