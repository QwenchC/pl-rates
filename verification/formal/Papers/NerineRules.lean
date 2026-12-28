import Papers.NerinePolicy
import Papers.WashValues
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
open Trails.Arc.Shield
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] {p : ℝ}

def actual (q : Plan) (d c b : ℝ) : Rule Z :=
  ⟨0,fun u => if cutoff q ≤ ‖-u.2‖ then -u.2 else (1+d) • (-u.2),
    fun w => if cutoff q ≤ ‖-w.1.2‖ then -w.1.2 else c • (-w.1.2)+b • (-w.2.2)⟩

def family (q : Plan) (n : ℕ) : Fin (n+2) → Rule Z :=
  Fin.cons (actual q q.h q.c₀ q.b₀) (Fin.cons (actual q q.d q.c₁ q.bf)
    (fun i => actual q (inc q (center n i.val)) q.c₁ q.bf))
def weights (q : Plan) (n : ℕ) : Fin (n+2) → ℝ :=
  Fin.cons (1-q.π') (Fin.cons (q.π'-q.β) (fun _ => q.β/n))

lemma weights_nn (g : Ready q) (i : Fin (n+2)) : 0 ≤ weights q n i := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · exact g.weights.1
  · exact g.weights.2.1
  · simp only [weights,Fin.cons_succ]
    exact div_nonneg g.βp (by positivity)

lemma weights_sum (q : Plan) (hn : 0 < n) : ∑ i, weights q n i=1 := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [weights,Fin.cons_zero,Fin.cons_succ,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

lemma weighted (q : Plan) (n : ℕ) (F : Smooth Z) :
    ∑ i, weights q n i*F.f ((family q n i).direct F)=finiteLoss q F n := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [weights,family,Fin.cons_zero,Fin.cons_succ,←Finset.mul_sum]
  change (1-q.π')*score q F q.h q.c₀ q.b₀+((q.π'-q.β)*score q F q.d q.c₁ q.bf+
    q.β/n*∑ i : Fin n, intervalScore q F (center n i.val))=_
  rw [Fin.sum_univ_eq_sum_range (fun i => intervalScore q F (center n i))]
  unfold finiteLoss Plan.mean avg
  rw [smul_eq_mul]
  ring

variable [MeasurableSpace Z] [BorelSpace Z]
lemma regular (q : Plan) (d c b : ℝ) : Regular (E:=Z) (actual q d c b) := by
  constructor <;> simp only [actual] <;> apply Measurable.ite <;> first
    | exact measurableSet_le (by fun_prop) (by fun_prop)
    | fun_prop

lemma family_regular (q : Plan) (i : Fin (n+2)) : Regular (E:=Z) (family q n i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
    simp only [family,Fin.cons_zero,Fin.cons_succ] <;> exact regular _ _ _ _

end PL01.Family.Coin.Seeds.Interval
