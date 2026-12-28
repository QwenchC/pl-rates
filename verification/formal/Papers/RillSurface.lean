import Papers.RillData
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)

def slope (x : D.Vector) : D.Vector := fun i => negGrad (D.R i).F (x i)
def height (x : D.Vector) := ofSeq fun i => credit (D.R i).F (x i)
def goal (x : D.Vector) := ofSeq fun i => (D.R i).F.f (x i)
def spot (x : D.Vector) := x+D.slope x
def feeAt (x y : D.Vector) := ofSeq fun i => fee (D.R i).F (x i) (y i)
def gapAt (x U : D.Vector) :=
  ofSeq fun i => Growth.gap (D.R i).F (D.R i).h (U i) (x i)
def hold (U : D.Vector) := ∀ i,Minor (D.R i).F (D.R i).h (U i)
def xb : D.Vector := fun i => (D.R i).x
def ya : D.Vector := fun i => (D.R i).y
def lastSite : D.Vector := fun i => (D.R i).out

lemma xb_eq : D.xb=W • D.gen := rfl
lemma ya_eq : D.ya=(1+a) • D.gen := rfl
lemma slope_a : D.slope 0=D.A := rfl
lemma slope_b : D.slope D.xb=D.B := rfl
lemma at_tag (I : Tag) : D.slope (D.site I)=D.grad I := rfl
lemma spot_a : D.spot 0=D.A := by rw [spot,zero_add,D.slope_a]
lemma spot_b : D.spot D.xb=D.xb+D.B := rfl
lemma initial : D.step^2*D.base=1 :=
  lift_eq (u:=fun i => (D.R i).δ^2*(D.R i).F.f 0) (v:=fun _ => 1) fun i => (D.ref i).unit

lemma height_zero : D.height 0=D.base-D.A ⬝ D.A/2 := rfl

lemma fee_eq (x y : D.Vector) :
    D.feeAt x y=D.height x-D.height y+D.slope y ⬝ (D.spot x-D.spot y) := rfl

lemma fee_nn (x y : D.Vector) : 0≤D.feeAt x y :=
  lift_le (u:=fun _ => 0) (v:=fun i => fee (D.R i).F (x i) (y i))
    fun i => (D.ref i).fees _ _

lemma fee_self (x : D.Vector) : D.feeAt x x=0 :=
  lift_eq (u:=fun i => fee (D.R i).F (x i) (x i)) (v:=fun _ => 0) fun _ => Coin.fee_self _ _

lemma fee_change (x y z : D.Vector) : D.feeAt x y-D.feeAt x z =
    D.feeAt z y+(D.slope y-D.slope z) ⬝ (D.spot x-D.spot z) := by
  simp only [D.fee_eq,sub_dot,dot_sub]
  ring

lemma gap_change (x y C : D.Vector) :
    D.gapAt x C=D.feeAt x y+D.gapAt y C+(C-D.slope y) ⬝ (D.spot x-D.spot y) := by
  have hh (x : D.Vector) :
      D.gapAt x C = D.height x-ofSeq (fun i => (D.R i).h)+C ⬝ D.spot x-len C^2/2 := rfl
  rw [hh,hh,D.fee_eq,dot_sub,sub_dot,sub_dot]
  ring

lemma surface : D.hold D.C := fun i => (D.ref i).minor
lemma planes (I : Tag) : D.hold (D.normal I) := fun i => (D.paid I i).1
lemma gap_nn {U : D.Vector} (h : D.hold U) (x : D.Vector) : 0≤D.gapAt x U :=
  lift_le (u:=fun _ => 0) (v:=fun i => Growth.gap (D.R i).F (D.R i).h (U i) (x i))
    fun i => (h i).gap_nn _
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
