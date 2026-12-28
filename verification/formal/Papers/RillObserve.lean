import Papers.RillIndex
import Papers.RillFees
import Papers.RillFactor
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c t x y w r s u v h η θ ε δ γ α μ τ : ℝ}

namespace Batch
variable (D : Batch)
variable (I : Tag)

def rError : D.Vector := fun i => (D.reading I i).choose
def normal : D.Vector := fun i => (D.reading I i).choose_spec.choose
def dev := D.normal I-D.C
def noiseAt := I.t⁻¹ • (D.rError I-(1-I.t) • D.e)-D.f
def shift := D.pert I+D.noiseAt I

lemma error (i : ℕ) : ‖D.rError I i‖≤D.ε i*‖D.grad I i‖ :=
  (D.reading I i).choose_spec.choose_spec.1

lemma paid (i : ℕ) : Supporting (D.R i) I.t (D.start I i) (D.rError I i) (D.normal I i) :=
  (D.reading I i).choose_spec.choose_spec.2

lemma estimates (i : ℕ) :
    Estimates (D.R i) (D.pert I i) (D.dev I i) (Growth.constant (max I.size referenceCost)) := by
  have h := D.ref i
  have he : D.ε i≤(D.R i).r^2 := by
    have := (D.live i).nn
    rw [(D.live i).mag,sq_sqrt (by positivity)]
    linarith only [sq_nonneg (D.η i)]
  exact h.estimates (D.loc I i) he (D.error I i) (D.paid I i)

lemma perpendicular : D.normal I ⬝ D.gen=0 :=
  lift_eq (u:=fun i => ⟪D.normal I i,(D.R i).gen⟫) (v:=fun _ => 0) fun i => (D.paid I i).2.1

lemma zero_read : D.normal I ⬝ (D.B+D.f+D.shift I)=0 := by
  apply lift_eq (u:=fun i => ⟪D.normal I i,(D.R i).readB+
    ((view (D.R i) I.t (D.start I i) (D.rError I i) (D.normal I i)).P+
     (view (D.R i) I.t (D.start I i) (D.rError I i) (D.normal I i)).b)⟫)
    (v:=fun _ => 0)
  intro i
  rw [reply_eq,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
    (D.paid I i).2.2,(D.paid I i).2.1]
  ring

lemma tail_bound :
    D.C ⬝ D.dev I ≤ D.B ⬝ D.dev I+D.ℓ₂-len (D.dev I)^2/2 := by
  apply lift_le (u:=fun i => ⟪(D.R i).C,D.dev I i⟫)
    (v:=fun i => ⟪(D.R i).B,D.dev I i⟫+(D.R i).tail-‖D.dev I i‖^2/2)
  intro i
  let R := D.R i
  have he : Minor R.F R.h (R.C+D.dev I i) := by
    rw [show D.dev I i=D.normal I i-R.C from rfl,add_sub_cancel]
    exact (D.paid I i).1
  have hg := he.gap_nn R.x
  have hy := (D.paid I i).2.1
  have ho : ⟪D.dev I i,R.gen⟫=0 := by
    rw [show D.dev I i=D.normal I i-R.C from rfl,inner_sub_left,hy,(D.ref i).ca,sub_self]
  rw [change_gap,tip,inner_sub_right,inner_add_right,Ref.x,real_inner_smul_right,ho,
    real_inner_comm _ (D.dev I i),real_inner_comm R.C] at hg
  change ⟪R.C,D.dev I i⟫ ≤ ⟪negGrad R.F R.x,D.dev I i⟫+Growth.gap R.F R.h R.C R.x-_
  unfold R at *
  rw [Ref.x]
  linarith only [hg]
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
