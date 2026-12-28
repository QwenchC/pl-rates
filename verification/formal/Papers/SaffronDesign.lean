import Papers.SaffronTest
import Papers.OrchidScale
import Papers.SaffronExtras
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Check
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Seeds
variable {q : Data} {ε ξ ω p c x y : ℝ}

open Seeds.Interval.Table

def mainWidth := W a₀^2*K₃
def radius (p : ℝ) := mainWidth*eta p
def mass (p c : ℝ) := 2*W a₀*(1/(1+2*c*(eta p)^2))
def layout (p c : ℝ) : Data :=
  ⟨a₀,mass p c,mass p c/a₀,(1/(2*W a₀))*radius p^2/(2*(1+a₀)),radius p,0,0⟩
def data (p c : ℝ) : Data :=
  let z := layout p c
  ⟨z.a,z.m,z.x,z.g,z.R,z.bound,
    z.bound*(z.R/z.m+(1/4)*z.R^2/z.x)/z.frac z.R⟩

lemma mass_rel (p c : ℝ) : (data p c).a*(data p c).x=(data p c).m :=
  mul_div_cancel₀ _ a_pos.ne'

lemma data_entry (p c : ℝ) {q : Data} (hq : q=data p c) (h : 0 < q.frac q.R) :
    q.b*q.frac q.R=q.H*(q.R/q.m+(1/4)*q.R^2/q.x) := by
  subst q
  exact div_mul_cancel₀ _ h.ne'

def lower (p c : ℝ) := Seeds.Interval.Table.scale p (1-p/(1-p)*(data p c).cost)
def lowExpr (p c : ℝ) :=
  (1-p/(1-p)*(data p c).cost-1+2*W a₀^2*p)/(p*(root3 p)^2)
lemma expression (hp : 0 < p) (c : ℝ) : lower p c=lowExpr p c := by
  rw [lower,Seeds.Interval.Table.scale,p_power hp,lowExpr]

structure Input (p c x : ℝ) : Prop where
  hp : 0 < p
  hl : p < 1
  speed : Checked (data p c) (p/(1-p))
  bound : x < lowExpr p c

end PL01.Family.Coin.Trails.Arc.Shield.Check
