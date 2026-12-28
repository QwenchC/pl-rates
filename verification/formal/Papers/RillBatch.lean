import Papers.RillActual
open Real Set Filter Asymptotics
open Hyperreal (ofSeq ofSeq_surjective ofSeq_le_ofSeq ofSeq_lt_ofSeq)
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Micro
open Growth Fixed


structure Batch where
  η : ℕ → ℝ
  ε : ℕ → ℝ
  s : ℕ → ℝ
  Wd : ∀ n,World (η n) (ε n)
  sp : ∀ n, 0< s n
  upperS : ∀ n,s n≤(Wd n).ref.r
  small : Near (ofSeq s) 0
  c : ℝ
  g : ℝ
  refBound : Lim (ofSeq η/ofSeq s)
  level : Near (ofSeq ε/ofSeq s^2) c
  speed : Near (ofSeq (fun i => (Wd i).ref.δ*√(s i))/ofSeq s^2) g

namespace Batch
variable (D : Batch)

abbrev Space (n : ℕ) := (D.Wd n).V
abbrev Vector := ∀ n,D.Space n
abbrev R (n : ℕ) := (D.Wd n).ref
lemma live (n : ℕ) : Live (D.R n) (D.η n) (D.ε n) := (D.Wd n).live
lemma ref (n : ℕ) : Shared (D.R n) := (D.live n).toShared
def S := ofSeq D.s
def rad := ofSeq fun i => (D.R i).r
def step := ofSeq fun i => (D.R i).δ
def noise := ofSeq D.ε
def A : D.Vector := fun i => (D.R i).A
def B : D.Vector := fun i => (D.R i).B
def C : D.Vector := fun i => (D.R i).C
def e : D.Vector := fun i => (D.R i).e
def f : D.Vector := fun i => (D.R i).f
def gen : D.Vector := fun i => (D.R i).gen
def mid : D.Vector := fun i => (D.R i).mid
def z : D.Vector := fun i => (D.R i).z
def ℓ := ofSeq fun i => (D.R i).slack
def ℓ₂ := ofSeq fun i => (D.R i).tail
def base := ofSeq fun i => (D.R i).F.f 0
def J := ofSeq fun i => game (D.η i) (D.ε i)
def price := (↑K-D.J)/D.S^2
def coarse := ofSeq fun i => (D.R i).coarse
lemma gen_eq : D.gen=D.A+D.e := rfl
lemma mid_eq : D.mid=a • D.A+D.B := rfl
lemma z_eq : D.z=D.mid+a • D.C := rfl
lemma Spos : 0<D.S := ofSeq_lt_ofSeq.mpr (Eventually.of_forall D.sp)
lemma Sn : Near D.S 0 := D.small
lemma rp : 0<D.rad := ofSeq_lt_ofSeq.mpr (Eventually.of_forall fun i => (D.ref i).rp)
lemma dp : 0<D.step := ofSeq_lt_ofSeq.mpr (Eventually.of_forall fun i => (D.ref i).δp)
lemma nn : 0≤D.noise := ofSeq_le_ofSeq.mpr (Eventually.of_forall fun i => (D.live i).nn)
lemma noise_scale : Near (D.noise/D.S^2) D.c := D.level
lemma cp : 0≤D.c := D.level.nn (div_nonneg D.nn (sq_nonneg _))
lemma gp : 0≤D.g := D.speed.nn (div_nonneg
  (lift_le (u:=fun _ => 0) fun i => mul_nonneg (D.ref i).δp.le (sqrt_nonneg _)) (sq_nonneg _))
end Batch

end PL01.Family.Coin.Noise.OracleGame.Micro
