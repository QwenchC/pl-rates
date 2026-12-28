import Papers.JuniperCap
import Papers.JettyGauge
import Papers.ElmBuild
import Papers.AsterMinimax
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' η D : ℝ}

namespace Chart
def terminalRadius (X : Chart) := √(2*(X.q-X.a*X.z^2))
def Full (X : Chart) := Planar.Bridge X.a X.R X.z X.terminalRadius
lemma Root.last_cost {X : Chart} (H : X.Root) :
    Planar.cost X.a X.terminalRadius+X.z^2=X.q/X.a := H.stationary.cost_final
lemma Root.last_range {X : Chart} (H : X.Root) :
    X.terminalRadius∈Icc 0 X.z := Ioo_subset_Icc_self H.stationary.radius_range
end Chart
namespace Delta.Data
structure Place (Y : Data) (u y d : ℝ) : Prop where
  side : 0<y
  front : u<1
  slope : ((1-u)/y)^2≤1/Y.S
  cost : u^2+y^2=Y.S-d*u
def Ready (Y : Data) := Y.Solved ∧ Y.Low ∧ 0≤Y.allow
def Hold (Y : Data) (x y d : ℝ) :=
  ∃ c T, Second x y Y.z Y.row.r c 0 T ∧ c≤Y.e^2*(d+x-Y.S)
def touch (Y : Data) (x : ℝ) := Y.cc-2*x

namespace Place
variable (P : Y.Place u y d)
include P
lemma tilt : 0<(1-u)/y := div_pos (sub_pos.mpr P.front) P.side
lemma free (H : Y.Good) :
    Free u y Y.z ((1-u)/y) (Pattern.depth ((1-u)/y) Y.z) (width ((1-u)/y)) :=
  free_of P.side H.z P.tilt (by rw [mul_div_cancel₀ _ P.side.ne'];ring)
lemma wide (H : Y.Good) : √Y.W2≤width ((1-u)/y) :=
  width_lower H.width0 (by rw [H.width_sq,H.W2_inv];exact add_le_add_right P.slope _)
lemma enough (H : Y.Good) : Y.row.R≤width ((1-u)/y) := by
  apply le_trans _ (P.wide H)
  apply (sq_le_sq₀ Good.posR.le H.width0.le).mp
  rw [H.R_sq,H.width_sq]
  exact H.smaller.le
lemma small (H : Y.Good) : Y.row.r∈Icc 0 (width ((1-u)/y)) :=
  ⟨H.posr.le,H.sorted.trans (P.enough H)⟩
end Place
end Delta.Data

end PL01.Family.TwoQuery.Slate
