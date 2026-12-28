import Papers.GustSupports
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

namespace Ref
variable (D : Ref E)

def row (t : ℝ) := (W+t) • D.gen
def slopeB (t : ℝ) := negGrad D.F (D.row t)
def exit (t : ℝ) (f : E) := (1+W+t) • D.gen+W • (D.slopeB t+f)
def slopeC (t : ℝ) (f : E) := negGrad D.F (D.exit t f)
def C₀ := negGrad D.F D.out
def vector (t : ℝ) (R : E) := a • D.A+D.slopeB t+a • R
def bill (t : ℝ) (f R : E) :=
  W*⟪D.slopeB t,D.e⟫+⟪R,D.e⟫+W*⟪R,f⟫

@[simp] lemma row_zero : D.row 0=D.x := by rw [row,add_zero];rfl
@[simp] lemma slopeB_zero : D.slopeB 0=D.B := by rw [slopeB,row_zero];rfl
@[simp] lemma exit_zero : D.exit 0 D.f=D.out := by rw [exit,add_zero,slopeB_zero];rfl
@[simp] lemma slopeC_zero : D.slopeC 0 D.f=D.C₀ := by rw [slopeC,exit_zero];rfl
@[simp] lemma vector_zero : D.vector 0 D.C=D.z := by rw [vector,slopeB_zero];rfl

def trialCost (t : ℝ) (f : E) :=
  a*fee D.F D.y 0+fee D.F D.y (D.row t)+a*fee D.F D.y (D.exit t f)
def fieldCost := D.trialCost 0 D.f
def coarse := √(D.r^2+D.r*D.fieldCost)
def resize (r : ℝ) : Ref E := {D with r:=r}

end Ref

lemma fee_gap (F : Smooth E) (i j : E) :
    fee F i j=gap F (F.f j) (negGrad F j) i-⟪negGrad F j,j⟫ := by
  rw [fee,gap,show credit F j=F.f j-⟪negGrad F j,negGrad F j⟫/2 from rfl,
    tip,inner_sub_right,inner_add_right (negGrad F j) j,real_inner_self_eq_norm_sq]
  ring

lemma whole (D : Ref E) (t h : ℝ) (f R : E) :
    D.F.f 0-h=‖D.vector t R‖^2+fee D.F 0 (D.row t)+
      (gap D.F h R (D.row t)-⟪R,D.exit t f⟫)+D.bill t f R+t*⟪D.slopeB t,D.gen⟫ := by
  have hs : ‖a • D.A+D.slopeB t+a • R‖^2=
      ‖D.A‖^2/2+‖D.slopeB t‖^2+‖R‖^2/2+2*a*⟪D.slopeB t,D.A⟫+
      ⟪R,D.A⟫+2*a*⟪R,D.slopeB t⟫ := by
    simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,aa,inner_add_left,
      real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm (D.slopeB t) D.A,real_inner_comm R D.A,real_inner_comm R (D.slopeB t)]
    linear_combination 2*⟪R,D.A⟫*aa
  rw [Ref.vector,hs]
  simp only [Ref.bill,Ref.exit,Ref.slopeB,Ref.gen,Ref.A,fee,gap,credit,tip,Ref.row,
    inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,W,
    inner_zero_right]
  ring

lemma tel0 (D : Ref E) (t : ℝ) (f : E) :
    D.F.f 0-D.F.f (D.exit t f)=‖D.vector t (D.slopeC t f)‖^2+
      fee D.F 0 (D.row t)+fee D.F (D.row t) (D.exit t f)+
      D.bill t f (D.slopeC t f)+t*⟪D.slopeB t,D.gen⟫ := by
  rw [fee_gap D.F (D.row t)]
  exact whole D t _ f (D.slopeC t f)

lemma tel (D : Ref E) (ho : ⟪D.C,D.out⟫=0) :
    D.F.f 0-D.h=‖D.z‖^2+D.slack+D.tail+D.bill 0 D.f D.C := by
  have hh := whole D 0 D.h D.f D.C
  rw [Ref.vector_zero,Ref.row_zero,Ref.exit_zero,ho,sub_zero,zero_mul,add_zero] at hh
  exact hh

end PL01.Family.Coin.Noise.Growth
