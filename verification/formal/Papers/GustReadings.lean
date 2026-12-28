import Papers.GustWall
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-! The scale assumptions immediately before VI (growth). The function is
translated up by δ⁻², so its minimum is zero and h=δ⁻²−J. The radius r is
√χ, τ=√η. No bound on the new P or Q is part of these assumptions. -/
structure Ref (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] where
  F : Smooth E
  δ : ℝ
  τ : ℝ
  r : ℝ
  h : ℝ
  e : E
  f : E
  C : E

structure Observation (E : Type u) where
  t : ℝ
  P : E
  Q : E
  b : E
  shift : E

namespace Ref
variable (D : Ref E)
def A := negGrad D.F 0
def gen := D.A+D.e
def x := W • D.gen
def B := negGrad D.F D.x
def readB := D.B+D.f
def y := (1+a) • D.gen
def out := (1+W) • D.gen+W • D.readB
def mid := a • D.A+D.B
def z := D.mid+a • D.C
def slack := fee D.F 0 D.x
def tail := gap D.F D.h D.C D.x
def debt (R : E) := a*fee D.F D.y 0+fee D.F D.y D.x+a*gap D.F D.h R D.y
def start (T : Observation E) := T.t • ((1+a) • D.A+T.shift)
def final (T : Observation E) := D.out+W • (T.P+T.b)
end Ref

structure Control (D : Ref E) (N : ℝ) : Prop where
  big : 10≤N
  radius : D.r∈Icc (0:ℝ) 1
  δp : 0<D.δ
  τp : 0<D.τ
  δτ : D.δ*D.τ≤D.r^2
  ratio : D.δ≤D.τ*D.r
  model : Model (D.δ^2) D.F
  minor : Minor D.F D.h D.C
  ca : ⟪D.C,D.gen⟫=0
  cb : ⟪D.C,D.readB⟫=0
  e : ‖D.e‖≤N*D.r^2
  f : ‖D.f‖≤N*D.r^2
  normC : ‖D.C‖≤N
  normD : ‖D.mid‖≤N
  center : ‖tip D.F D.y-tip D.F 0‖≤N
  ct : ‖tip D.F D.y-D.C‖≤N
  first : D.slack≤N*D.r^2
  last : D.tail≤N*D.r^2
  value : D.F.f D.out-D.h≤N*D.r^2
  upper : ‖D.z‖^2≤K+N*D.r^2
  credit0 : 1-N*D.r^2≤D.δ^2*credit D.F D.y
  slacks : D.δ*D.debt D.C≤D.τ*(N*D.r^2)

structure Seen (D : Ref E) (T : Observation E) (N : ℝ) : Prop where
  rate : 0<T.t
  cap : T.t≤1
  inv : 1≤N*T.t
  shift : ‖T.shift‖≤N*D.r
  read : ‖T.b‖≤N*D.r^2
  point : negGrad D.F (D.start T)=(1-T.t) • D.A + T.t • (D.B+T.P)
  extra : Minor D.F D.h (D.C+T.Q)
  ca : ⟪D.C+T.Q,D.gen⟫=0
  cb : ⟪D.C+T.Q,D.readB+(T.P+T.b)⟫=0

lemma a_lower : 1/2≤a := by nlinarith only [aa,ap]
lemma a_upper : a≤3/4 := by nlinarith only [aa,ap]
lemma Wl : 2≤W := by rw [W];linarith only [a_lower]
lemma Wu : W≤3 := by rw [W];linarith only [au]
lemma Kp : 0<K := mul_pos (by norm_num) (sq_pos_of_pos wp)
lemma Ku : K≤18 := by unfold K;nlinarith only [wp,Wu]
lemma mass : 1+a*2=W := by unfold W;ring

end PL01.Family.Coin.Noise.Growth
