import Papers.NerineSquare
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
variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

def cutoff (q : Plan) := 2*q.W*√q.D
def branch (q : Plan) (d c b : ℝ) : Alg E
  | [] => 0
  | [(_,u)] => if cutoff q ≤ ‖-u‖ then -u else (1+d) • (-u)
  | (_,u) :: (_,v) :: _ => if cutoff q ≤ ‖-u‖ then -u else c • (-u)+b • (-v)
def score (q : Plan) (F : Smooth E) (d c b : ℝ) :=
  F.f (query F (branch q d c b) 2)
def intervalScore (q : Plan) (F : Smooth E) (s : ℝ) := score q F (inc q s) q.c₁ q.bf
def finiteLoss (q : Plan) (F : Smooth E) (n : ℕ) :=
  q.mean (score q F q.h q.c₀ q.b₀) (score q F q.d q.c₁ q.bf)
    (avg n (fun i => intervalScore q F (center n i)))
def bound (q : Plan) (x : ℝ) := 1-q.D*(q.k-4*q.W^2*(cost q+x))

lemma score_eq (q : Plan) (F : Smooth E) (d c b : ℝ) :
    score q F d c b = F.f (if cutoff q ≤ ‖negGrad F 0‖ then negGrad F 0
      else c • negGrad F 0+b • negGrad F (if cutoff q ≤ ‖negGrad F 0‖ then negGrad F 0
        else (1+d) • negGrad F 0)) := by
  rfl

lemma early (g : Ready q) (h : 0 < margin q) (m : Model q.D F) (f : F.f 0=1)
    (ha : negGrad F 0=A) (he : cutoff q ≤ ‖A‖) {x : ℝ} (hx : 0 ≤ x) :
    F.f A ≤ bound q x := by
  have hc := pow_le_pow_left₀ (show 0 ≤ cutoff q from
    mul_nonneg (mul_nonneg (by norm_num) g.W) (sqrt_nonneg _)) he 2
  rw [cutoff,mul_pow,Real.sq_sqrt g.hp.le] at hc
  unfold bound
  linarith only [f,hc,initial g m ha,mul_le_mul_of_nonneg_left g.kmax g.hp.le,
    mul_nonneg (mul_nonneg g.hp.le (sq_nonneg q.W)) (add_nonneg (g.cost h) hx)]

lemma mesh_nn (g : Ready q) (n : ℕ) : 0 ≤ mesh q n :=
  div_nonneg (mul_nonneg g.L.1 (sq_nonneg _)) (by positivity)

theorem finite (g : Ready q) (h : 0 < margin q) (m : Model q.D F) (f : F.f 0=1)
    (hn : 0 < n) : finiteLoss q F n ≤ bound q (mesh q n) := by
  let A := negGrad F 0
  let B := negGrad F (q.siteB A)
  by_cases he : cutoff q ≤ ‖negGrad F 0‖
  · simp only [finiteLoss,intervalScore,score_eq,ite_eq_left he,avg_const hn,Plan.mean_const]
    exact early g h m f rfl he (mesh_nn g n)
  let P := negGrad F (q.siteT A)-B
  let H := avg n (shifts q F A n)
  have t : negGrad F (q.siteT A)=B+P := (add_sub_cancel _ _).symm
  have r : Sample q F n A B P H (negGrad F (q.left A B))
      (negGrad F (q.right A (B+P))) (negGrad F (q.right A (B+(P+H)))) :=
    ⟨hn,rfl,rfl,t,rfl,rfl,rfl,rfl⟩
  have hu := combine r g h m
  have hh : finiteLoss q F n=midLoss q F A B n := by
    simp only [finiteLoss,intervalScore,score_eq,ite_eq_right he,midLoss,orbit,point_zero]
    rfl
  have hw := pow_le_pow_left₀ (norm_nonneg _) (not_le.mp he).le 2
  rw [cutoff,mul_pow,Real.sq_sqrt g.hp.le] at hw
  rw [f] at hu
  rw [hh,bound]
  change ‖A‖^2 ≤ _ at hw
  linarith only [hu,mul_le_mul_of_nonneg_left hw (add_nonneg (g.cost h) (mesh_nn g n))]

end PL01.Family.Coin.Seeds.Interval
