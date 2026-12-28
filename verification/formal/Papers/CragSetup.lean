import Papers.MeanAverage
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

structure Spec where
  c : ℝ
  data : Plan
  star : Label
  ell : ℝ
  strength : ℝ
  goal : ℝ
  tol : ℝ
  cp : 0≤c
  valid : Valid c data
  anchor : Mean.Star c data star
  cost : data.fee<ell
  stiff : 1< strength
  gp : 0<goal
  tp : 0< tol
  starGap : strength*(Mean.radius star-0)^2/2<Mean.level ell star

structure Tick where
  pt : Label
  time : ℝ
  slope : ℝ

namespace Spec
variable (S : Spec)
def k (X : Tick) := Mean.level S.ell X.pt
def K := Mean.level S.ell S.star
def good (X : Tick) := Stable S.c S.data S.star X.pt
def diff (x y : ℝ) := S.strength*(x-y)^2/2
def line (X Y : Tick) := S.k Y+S.diff (Mean.radius X.pt) (Mean.radius Y.pt)≤S.k X+X.slope*(Y.time-X.time)
def reserve (X : Tick) := S.diff (Mean.radius X.pt) 0<S.k X-X.slope*X.time
def ahead (X : Tick) := S.k X+S.diff (Mean.radius X.pt) (Mean.radius S.star)<S.K
def normal (X : Tick) := X.pt=node S.ell (S.k X) (Mean.radius X.pt)
def next (X : Tick) (p : Label) :=
    S.k X+S.diff (Mean.radius X.pt) (Mean.radius p)<Mean.level S.ell p
def gap (X : Tick) := S.K-S.k X+a/2*(Mean.radius S.star-Mean.radius X.pt)^2

lemma pos : 0<S.strength := zero_lt_one.trans S.stiff
lemma diff_nn (x y : ℝ) : 0≤S.diff x y := div_nonneg (mul_nonneg S.pos.le (sq_nonneg _)) zero_le_two
lemma diff_eq (x y : ℝ) : S.diff x y=S.diff y x := by rw [diff,diff,sub_sq_comm]
lemma reserve_star : S.diff (Mean.radius S.star) 0<S.K := S.starGap
lemma star_ok : Stable S.c S.data S.star S.star := ⟨S.anchor.toAdmissible,fun _ => rfl⟩

lemma far : Mean.Admissible S.c S.data (zeroRow S.ell 0 0) ∧
    0< Mean.slack (zeroRow S.ell 0 0) S.star := by
  have h := higher S.valid S.anchor (far_ok S.valid) (sub_pos.mpr S.cost)
  simpa [Mean.height,Mean.price,Mean.radius,zeroRow] using h

lemma level_node (x y : ℝ) : Mean.level S.ell (node S.ell x y)=x := by
  simp only [Mean.level,node,zeroRow,Mean.height,Mean.price,Mean.radius,β]
  ring
lemma regular {X : Tick} (he : S.ahead X) :
    0< Mean.slack (node S.ell (S.k X) (Mean.radius X.pt)) S.star := by
  rw [node_gap S.anchor.zi]
  unfold ahead diff K at he
  linarith only [he,mul_le_mul_of_nonneg_right S.stiff.le (sq_nonneg (Mean.radius X.pt-Mean.radius S.star))]
end Spec

structure Chain (S : Spec) (T : Set Tick) (L R : Tick) : Prop where
  fin : T.Finite
  left : L∈T
  right : R∈T
  zero : L.time=0
  large : S.goal≤R.time
  front : κ*S.goal≤L.slope
  safe : ∀ X∈T,S.good X
  pos : ∀ X∈T,0<X.slope
  range : ∀ X∈T, 0≤X.time ∧ X.time≤R.time
  low : ∀ X∈T,X.time=0 → X=L
  control : ∀ X∈T,∀ Y∈T,S.line X Y
  cover : ∀ t∈Ico (0:ℝ) R.time,∃ X∈T,∃ Y∈T,X.time≤ t ∧ t<Y.time ∧
    κ*(S.goal-t)≤Y.slope ∧ S.k Y-S.k X≤S.tol

end PL01.Family.Coin.Noise.OracleGame.Ladder
