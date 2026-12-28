import Papers.RillBatch
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed
variable {i j l n k d : ℕ} {p q b c x y w r s u v h η θ ε δ γ α μ τ : ℝ}

structure Tag where
  idx : ℝ
  time : ℝ
  ordinary : 0≤ idx
  kind : time=0 ∨ idx=0

def bend (x : ℝ) : Tag := ⟨0,x,le_rfl,Or.inr rfl⟩
def plain (x : ℝ) : Tag := ⟨max x 0,0,le_max_right _ _,Or.inl rfl⟩

namespace Tag
variable (I : Tag)

def t : ℝ := (1+I.idx)⁻¹
def size := max I.idx |I.time|
lemma pos : 0<I.t := inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one I.ordinary)
lemma wt : (1+I.idx)*I.t=1 :=
  mul_inv_cancel₀ (add_pos_of_pos_of_nonneg zero_lt_one I.ordinary).ne'
lemma ratio : 1-I.t=I.idx*I.t := by linarith only [I.wt]
lemma t_le : I.t≤1 := by linarith only [I.ratio,mul_nonneg I.ordinary I.pos.le]
@[simp] lemma bend_t (x : ℝ) : (bend x).t=1 := by simp [t,bend]
@[simp] lemma time_b (x : ℝ) : (bend x).time=x := rfl
@[simp] lemma idx_b (x : ℝ) : (bend x).idx=0 := rfl
@[simp] lemma time_p (x : ℝ) : (plain x).time=0 := rfl
lemma idx_p (h : 0≤x) : (plain x).idx=x := max_eq_left h
lemma t_p (h : 0≤x) : (plain x).t=(1+x)⁻¹ := by rw [t,idx_p h]
end Tag

namespace Batch
variable (D : Batch)

def start (I : Tag) : D.Vector := fun i => (-D.s i*I.time*a) • (D.R i).gen
def site (I : Tag) : D.Vector := fun i => I.t • ((D.R i).y+D.start I i)
def grad (I : Tag) : D.Vector := fun i => negGrad (D.R i).F (D.site I i)
def pert (I : Tag) : D.Vector := fun i => perturb (D.R i) I.t (D.start I i)
def offset (I : Tag) : D.Vector := (1+a) • D.e+D.start I
def back (I : Tag) : D.Vector := fun i => tip (D.R i).F (D.site I i)-(D.R i).A

lemma loc (I : Tag) (i : ℕ) : Position (D.R i) I.size I.t (D.start I i) := by
  rcases I.kind with h|h
  · exact Or.inl ⟨I.idx,⟨I.ordinary,le_max_left _ _⟩,rfl,by simp [start,h]⟩
  exact Or.inr ⟨I.time,abs_le.mp (le_max_right _ _),D.s i,⟨(D.sp i).le,D.upperS i⟩,
    by simp [Tag.t,h],rfl⟩

lemma moves (I : Tag) : D.grad I=(1-I.t) • D.A+I.t • (D.B+D.pert I) :=
  funext fun i => point_eq I.pos (D.R i) (D.start I i)

lemma leg (I : Tag) : D.back I=I.t • (D.mid+D.offset I+D.pert I) := by
  change D.site I+D.grad I-D.A=_
  rw [D.moves]
  have he : D.site I=I.t • ((1+a) • D.gen+D.start I) := rfl
  rw [he,D.mid_eq,D.gen_eq,offset]
  module

lemma reading (I : Tag) (i : ℕ) :
    ∃ f R,‖f‖≤D.ε i*‖D.grad I i‖ ∧ Supporting (D.R i) I.t (D.start I i) f R := by
  have he : (I.t*(1+a+ -D.s i*I.time*a)) • (D.R i).gen=D.site I i := by
    rw [site,start,Ref.y,mul_smul,add_smul]
  obtain ⟨f,h⟩ := (D.live i).every (I.t*(1+a+ -D.s i*I.time*a))
  rw [floors,he] at h
  obtain ⟨R,hR⟩ := supporting (D.ref i).control (t:=I.t) (j:=D.start I i) (f:=f) h.2
  exact ⟨f,R,h.1,hR⟩
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
