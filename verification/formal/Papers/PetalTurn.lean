import Papers.PetalJoin
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
variable {a b c d e f h k l m n p q r s t u v w x y z A B C H K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}

def turn (v : ℝ) (D Z : Space) (t : ℝ) := t • D+cap v t • Z

lemma cap_anti (hv : 0<v) (hs : 0≤ s) (ht : s≤ t) : cap v t≤cap v s := by
  exact sqrt_le_sqrt (sub_le_sub_left
    (pow_le_pow_left₀ (div_nonneg hs hv.le) (div_le_div_of_nonneg_right ht hv.le) 2) _)
lemma cap_step (hv : 0<v) (hh : 0≤h) (ht : reach v h≤ t) : cap v t≤ t*h :=
  calc cap v t ≤ cap v (reach v h) := cap_anti hv (reach_pos hv _).le ht
       _ = reach v h*h := cap_reach hv hh
       _ ≤ t*h := mul_le_mul_of_nonneg_right ht hh

lemma turn_cont (v : ℝ) (D Z : Space) : Continuous (turn v D Z) :=
  (continuous_id'.smul continuous_const).add ((cap_cont v).smul continuous_const)
lemma turn_tip (hv : 0<v) (hh : 0≤h) (D Z : Space) :
    turn v D Z (reach v h)=(reach v h) • (D+h • Z) := by
  rw [turn,cap_reach hv hh,smul_add,smul_smul]
lemma turn_dot (v t : ℝ) (D Z G : Space) :
    ⟪G,turn v D Z t⟫=t*⟪G,D⟫+cap v t*⟪G,Z⟫ := by
  rw [turn,inner_add_right,real_inner_smul_right,real_inner_smul_right]
lemma turn_component (v t : ℝ) (D Z : Space) (i : Fin 3) :
    turn v D Z t i = t*D i+cap v t*Z i := rfl

lemma turn_run (A : Sector v h k) (hd : ⟪D,D⟫=1/v^2)
    (hz : ⟪Z,Z⟫=1) (ho : ⟪D,Z⟫=0) :
    Run (turn v D Z) (reach v h) (reach v k) := by
  rw [real_inner_self_eq_norm_sq] at hd hz
  refine ⟨A.sorted,turn_cont _ _ _,?_⟩
  intro t ht
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [turn,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,hd,hz,cap_sq (A.range ht),div_pow]
  ring

lemma turn_share (A : Sector v h k) (hd : ⟪G,D⟫=d)
    (hz : ⟪G,Z⟫=z) (hn : 0≤z) (hle : d+h*z≤1) :
    Share (turn v D Z) (reach v h) (reach v k) G ((1-d)*m₁ v h k-z*m₀ v h k) := by
  constructor
  · intro t ht
    rw [turn_dot,hd,hz]
    have hu := mul_le_mul_of_nonneg_right (cap_step A.pos A.hnn ht.1) hn
    linarith [mul_le_mul_of_nonneg_left hle (A.range ht).1]
  have e : (fun t => t-⟪G,turn v D Z t⟫)=(fun t => (1-d)*t-z*cap v t) := by
    funext t
    rw [turn_dot,hd,hz]
    ring
  rw [e,intervalIntegral.integral_sub ((continuous_id'.intervalIntegrable _ _).const_mul _)
    (((cap_cont v).intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,Sector.first_eq,A.area_eq]

lemma turn_active (hd : ⟪G,D⟫=1) (hz : ⟪G,Z⟫=0) (v t : ℝ) :
    ⟪G,turn v D Z t⟫=t := by rw [turn_dot,hd,hz,mul_one,mul_zero,add_zero]

end PL01.Family.TwoQuery.Pattern
