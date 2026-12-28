import Papers.ActionLine
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] 
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m k σ Jx δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}

namespace Line

variable (B : Model E p ℓ β)

def error (U : State) (K M m k : ℝ) :=
  |(U.A-K*ℓ)*U.r^2| *(M^2/2)+
  |(K*(1-β)-U.H)*U.r| *‖B.X‖*M+
  |(-K*(β-ℓ)-U.N)*U.r| *‖B.Y‖*M+
  B.extra U B.X (debt B.sec B.jump) (debit (1-β) (β-ℓ) m k B.X B.Y)

omit [CompleteSpace E] in
lemma linear_est (ha : 0≤r) (hz : ‖Z‖≤r*M) (a : ℝ) (P : E) :
    a*⟪P,Z⟫≤|a*r| *‖P‖*M := by
  calc
    _ ≤ |a*⟪P,Z⟫| := le_abs_self _
    _ ≤ |a| *(‖P‖*(r*M)) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (abs_nonneg _)
    _ = _ := by rw [abs_mul,abs_of_nonneg ha];ring

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma quadratic_est (hz : ‖Z‖≤r*M) (a : ℝ) :
    a*(‖Z‖^2/2)≤|a*r^2| *(M^2/2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
  calc
    _ ≤ |a| *((r*M)^2/2) :=
      mul_le_mul (le_abs_self _) (by linarith only [h]) (by positivity) (abs_nonneg _)
    _ = _ := by ring

lemma comparison (c0 : ℝ) (hk : 0<K) (hd : 0≤U.d)
    (hz : Z∈B.D) :
    B.value U B.X (debt B.sec B.jump) c0 Z - K*(B.F Z-B.F 0) ≤
    (U.A-K*ℓ)*(‖Z‖^2/2)+(K*(1-β)-U.H)*⟪B.X,Z⟫+
    (-K*(β-ℓ)-U.N)*⟪B.Y,Z⟫+B.extra U B.X (debt B.sec B.jump) c0 := by
  have h := mul_le_mul_of_nonneg_left (B.lower hz) hk.le
  rw [B.slope,inner_add_left,real_inner_smul_left,real_inner_smul_left] at h
  have q := debt_nn B.sec Z
  rw [debt] at q
  have hf := mul_nonneg hd (show 0≤psi B.sec Z by linarith only [q,sq_nonneg ‖Q B.sec Z‖])
  rw [Model.value]
  linarith only [h,hf]

lemma estimate (hk : 0<K) (hr : 0<U.r) (hd : 0≤U.d)
    (hz : Z∈B.D) (hh : ‖Z‖≤U.r*M) :
    B.value U B.X (debt B.sec B.jump) (debit (1-β) (β-ℓ) m k B.X B.Y) Z -
      K*(B.F Z-B.F 0) ≤ error B U K M m k :=
  (comparison B _ hk hd hz).trans (add_le_add (add_le_add
    (add_le_add (quadratic_est hh _) (linear_est hr.le hh _ _))
    (linear_est hr.le hh _ _)) le_rfl)
end Line
end PL01.Family.PG.Action
