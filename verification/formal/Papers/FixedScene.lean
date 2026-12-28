import Papers.FixedBase
import Papers.FixedWeighted
import Papers.FixedSpeed
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

variable {N : ℕ} {G H M T S : ℕ → E}

def unitRow : Table := fun _ j => if j=0 then 1 else 0

def costly (F : Smooth E) (N : ℕ) (A : Table) :=
  F.f 0-output F A N ≤ 2*weight N^2

structure Scene (F : Smooth E) (N : ℕ) (δ : ℝ) : Prop where
  hn : 2 ≤ N
  hp : 0 < δ
  small : δ ≤ 1/4
  law : Model (δ^2) F
  norm : δ^2*F.f 0=1
  unit : costly F N unitRow
  ref : costly F N (ideal N)
  sweep : ∀ k ≤ N, ∀ l < k, ∀ t : ℝ, |t|=√δ → costly F N (vary N k l t)

def gp (F : Smooth E) (N : ℕ) := gradients F (ideal N)
def loc (F : Smooth E) (N : ℕ) := site F (ideal N)
def whole (F : Smooth E) (N : ℕ) := center N (gp F N)
def partialSum (F : Smooth E) (N i : ℕ) := front N (gp F N) i

lemma unit_site (F : Smooth E) (hn : 0<N) : site F unitRow N=negGrad F 0 := by
  rw [played]
  simp [place,unitRow,ite_smul,Finset.mem_range,hn,gradients]

namespace Scene
variable (m : Scene F N δ)
include m

lemma len : 0<N := by have := m.hn;omega
lemma root : √δ ∈ Ioc (0:ℝ) (1/2) :=
  ⟨sqrt_pos.mpr m.hp,Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [m.small]⟩⟩
lemma unitRange : δ ≤ 1 := by linarith only [m.small]
lemma err : δ ≤ √δ := Real.le_sqrt_of_sq_le (by nlinarith only [m.hp,m.unitRange])
lemma supports : Supports F := m.law.fees (sq_pos_of_pos m.hp)
lemma start_bound : calm F N := by
  have hu := m.unit
  rw [costly,output,unit_site F m.len] at hu
  have hh := rem_upper F 0 (negGrad F 0)
  rw [rem,sub_zero,real_inner_self_eq_norm_sq] at hh
  unfold calm
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0)
    (by linarith only [weight_bound m.len])
  linarith only [hu,hh]

lemma size {A : Table} (ha : Narrow N A) (hi : i ≤ N) :
    ‖site F A i‖ ≤ high N ∧ ‖gradients F A i‖ ≤ high N :=
  sizes ha m.start_bound hi

lemma at_zero : ‖negGrad F 0‖ ≤ high N := by
  simpa only [gradients,start] using (m.size (narrow N) (Nat.zero_le N)).2

omit m in
lemma fees (F : Smooth E) (hb : ‖y‖ ≤ high N) : fee F 0 y ≤ high N^2 := by
  have hv := rem_upper F y 0
  rw [fee_eq,zero_sub,norm_neg] at hv
  linarith only [hv,pow_le_pow_left₀ (norm_nonneg _) hb 2,sq_nonneg (high N),
    sq_nonneg ‖negGrad F 0-negGrad F y‖]

end Scene

end Coin.Fixed
end PL01.Family
