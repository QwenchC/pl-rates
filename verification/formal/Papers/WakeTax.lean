import Papers.WakeRate
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

variable {T : ℝ} {H : Vec ι} {X : ℝ → E}
variable {N : Grid ι}

def force (G : ι → E) (Z : E) (A : Jet ι) := Z+evalVec G (theta A)
def tax (G : ι → E) (δ T τ : ℝ) (Z : E) (A : Jet ι) := T/τ*‖force G Z A‖/δ

omit [DecidableEq ι] in section
lemma force_eq (G : ι → E) (Z : E) (A : Jet ι) :
    force G Z A=Z+A.L • velocity G A := by
  simp only [force,velocity,evalVec,theta,Finset.smul_sum,smul_smul]

lemma force_norm (K : Gram N G) (Z : E) (A : Jet ι) :
    ‖force G Z A‖^2=‖Z‖^2+2*A.L*⟪Z,velocity G A⟫+A.L^2*form N A.v A.v := by
  rw [force_eq,norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs,←real_inner_self_eq_norm_sq (velocity G A)]
  rw [velocity,K.product]
  ring

lemma support_diff (G : ι → E) (δ T : ℝ) (H : Vec ι) (τ : ℝ) (A : Jet ι) (Y V : E) :
    dotV (theta A) (slack G δ T H τ V A)-dotV (theta A) (slack G δ T H τ Y A)=
    ⟪evalVec G (theta A),V-Y⟫/δ := by
  rw [left_vec,dotV,dotV,←sum_sub_distrib,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [slack,slack,inner_sub_right]
  ring

lemma variation (G : ι → E) (N : Grid ι) (δ T : ℝ) (H : Vec ι) (τ : ℝ) (Y V Z : E)
    (c : ℝ) (A : Jet ι) :
    loss G N δ T H τ V Z c A-loss G N δ T H τ Y Z c A=⟪force G Z A,V-Y⟫/δ := by
  rw [loss,loss,force,inner_add_left,add_div,inner_sub_right Z]
  linear_combination support_diff G δ T H τ A Y V
end

namespace Trial
variable (K : Trial G N δ T H X τ)
include K

lemma slope_cost (R : Route M δ I A) (hc : ‖Z‖^2≤2*c*A.L) :
    δ*tax G δ T τ Z A≤ term G N T τ Z c A := by
  rw [tax,mul_div_cancel₀ _ K.scale.ne',term]
  have hl := R.positive
  apply le_of_mul_le_mul_left _ (show 0<2*A.L by positivity)
  linear_combination sq_nonneg (T/τ*A.L-‖force G Z A‖) + hc + force_norm K.gram Z A

omit [DecidableEq ι] in
lemma slope_move (h₀ : 0≤A.t) (h₁ : A.t≤B.t) (h₂ : B.t≤τ) (Z : E) :
    -(B.t-A.t)*tax G δ T τ Z B≤⟪force G Z B,X (B.t/τ)-X (A.t/τ)⟫/δ := by
  have ht := K.time
  have hm := K.test.lip (B.t/τ) ⟨div_nonneg (h₀.trans h₁) ht.le,(div_le_one ht).mpr h₂⟩
    (A.t/τ) ⟨div_nonneg h₀ ht.le,(div_le_one ht).mpr (h₁.trans h₂)⟩
  rw [←sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) ht.le)] at hm
  have he := (abs_le.mp (abs_real_inner_le_norm (force G Z B) (X (B.t/τ)-X (A.t/τ)))).1
  rw [tax,←mul_div_assoc]
  apply (div_le_div_iff_of_pos_right K.scale).mpr
  linear_combination he+‖force G Z B‖*hm
end Trial

end PL01.Family.Coin.Fixed.Core.Saddle
