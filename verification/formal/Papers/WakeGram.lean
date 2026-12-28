import Papers.SailResult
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

def Gram (M : Grid ι) (G : ι → E) := ∀ i j,M i j=⟪G i,G j⟫
def evalVec (G : ι → E) (U : Vec ι) := ∑ i,U i • G i
def motion (δ : ℝ) (G : ι → E) (A : Jet ι) := δ • evalVec G A.path
def velocity (G : ι → E) (A : Jet ι) := evalVec G A.v

omit [DecidableEq ι] in section
lemma right_vec (G : ι → E) (U : Vec ι) (Z : E) :
    ⟪Z,evalVec G U⟫=∑ i,U i*⟪Z,G i⟫ := by
  simp only [evalVec,inner_sum,real_inner_smul_right]

lemma left_vec (G : ι → E) (U : Vec ι) (Z : E) :
    ⟪evalVec G U,Z⟫=∑ i,U i*⟪G i,Z⟫ := by
  simp only [evalVec,sum_inner,real_inner_smul_left]

namespace Gram
variable (K : Gram M G)
include K
omit [Fintype ι] in
lemma symmetric : symm M := fun i j => by rw [K,K,real_inner_comm]

lemma apply_vec (U : Vec ι) (i : ι) : ⟪G i,evalVec G U⟫=act M U i := by
  rw [right_vec,act]
  exact sum_congr rfl fun j _ => by rw [K,mul_comm]

lemma product (U V : Vec ι) : ⟪evalVec G U,evalVec G V⟫=form M U V := by
  simp only [left_vec,K.apply_vec,form]

lemma norm (H : Aligned M δ I A) : ‖velocity G A‖=1 := by
  have h := K.product A.v A.v
  rw [real_inner_self_eq_norm_sq,H.norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow];exact h)
end Gram
end

lemma motion_d (hd : 0<δ) (K : Axis M I A.t) (G : ι → E) (Z : E) (x : ℝ) :
    HasDerivAt (fun y => ⟪Z,motion δ G (fly M δ I A y)⟫)
      (δ*dilation M δ I A.t x*⟪Z,velocity G (fly M δ I A x)⟫) x := by
  simp only [motion,real_inner_smul_right,right_vec,velocity]
  rw [mul_assoc,mul_sum (s:=Finset.univ)]
  have e := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (path_d hd K i x).mul_const ⟪Z,G i⟫)
  convert! e.const_mul δ using 1
  congr 1
  exact sum_congr rfl fun i _ => by ring

end PL01.Family.Coin.Fixed.Core.Saddle
