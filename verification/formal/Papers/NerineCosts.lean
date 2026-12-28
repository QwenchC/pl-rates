import Papers.NerineDues
import Papers.NerineMesh
import Papers.SeedResidual
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}

def weigh (a b c : ℝ) := |a|+1.5*|b|+4*|c|
def base (q : Plan) :=
  |q.pureTerm (q.W/8)| *2.5^2+weigh (q.ah+q.L*diam q) q.bh q.ch*diam q+
    |q.hh| *diam q^2+scatter q+q.t*q.sigma*diam q^2/4+q.k*q.D*2.5
def linear (q : Plan) :=
  weigh (q.ap+q.L*diam q) q.bp q.cp+|q.ph| *diam q+q.t*q.ω*diam q
def quad (q : Plan) := |q.pp-q.L/2|
def margin (q : Plan) := q.L/2-quad q
def cost (q : Plan) := base q+linear q*diam q+quad q*diam q^2+
    (linear q+2*quad q*diam q)^2/(4*margin q)

variable {A B C H P : E}
lemma three (a b c : ℝ) (hB : ‖B‖ ≤ 1.5*‖A‖) (hC : ‖C‖ ≤ 4*‖A‖)
    {r : ℝ} (hP : ‖P‖ ≤ r) :
    -(weigh a b c*‖A‖*r) ≤ a*⟪A,P⟫+b*⟪B,P⟫+c*⟪C,P⟫ := by
  unfold weigh
  linarith only [mixed A P a _ _ le_rfl hP,mixed B P b _ _ hB hP,mixed C P c _ _ hC hP]

lemma errors (g : Ready q) {e : ℝ} (he : 0 ≤ e)
    (hB : ‖B‖ ≤ 1.5*‖A‖) (hC : ‖C‖ ≤ 4*‖A‖) (hH : ‖H‖ ≤ diam q*‖A‖) (P : E) :
    q.L*(e+‖P‖^2/2-diam q*⟪A,P+H⟫)+offset q ‖A‖ ‖P‖+scatter q*‖A‖^2 ≤
      q.residual (q.W/8) A B C P H e+base q*‖A‖^2+linear q*‖A‖*‖P‖+quad q*‖P‖^2 := by
  have hu : ‖A-B‖ ≤ 2.5*‖A‖ := by linarith only [hB,norm_sub_le A B]
  have hh := square_charge (-q.hh) hH
  have hp := mixed P H (-q.ph) _ _ le_rfl hH
  rw [abs_neg] at hh hp
  rw [inner_add_right]
  unfold offset Plan.residual base linear quad
  linarith only [square_charge (q.pureTerm (q.W/8)) hu,
    square_charge (q.pp-q.L/2) (le_refl ‖P‖),hh,hp,mul_le_mul_of_nonneg_right g.γ he,
    three (q.ap+q.L*diam q) q.bp q.cp hB hC (le_refl ‖P‖),
    three (q.ah+q.L*diam q) q.bh q.ch hB hC hH]

lemma Ready.linear (g : Ready q) : 0 ≤ linear q := by
  have ht := g.t
  have ho := g.om
  have hd := g.diam
  unfold Interval.linear weigh
  positivity

lemma Ready.base (g : Ready q) : 0 ≤ base q := by
  have ht := g.t
  have hd := g.diam
  have hm : 0 ≤ q.sigma := by
    unfold Plan.sigma
    linarith only [g.u,g.ω,g.M,g.βp,g.ap]
  have hb := g.βp
  have hk := g.k
  have hp := g.hp
  unfold Interval.base weigh scatter
  positivity

end PL01.Family.Coin.Seeds.Interval
