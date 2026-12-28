import Papers.NerineSize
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

def orbit (q : Plan) (F : Smooth E) (A : E) (s : ℝ) :=
  F.f (q.right A (negGrad F (point q A s)))
def midLoss (q : Plan) (F : Smooth E) (A B : E) (n : ℕ) :=
  q.mean (F.f (q.left A B)) (orbit q F A 0)
    (avg n (fun i => orbit q F A (center n i)))
def scatter (q : Plan) := q.β*q.bf^2*diam q^2/2

lemma quadratic (F : Smooth E) (x y : E) :
    |F.f y-F.f x-⟪F.g x,y-x⟫| ≤ ‖y-x‖^2/2 := by
  simpa only [add_sub_cancel] using F.quadratic x (y-x)

namespace Sample
variable (r : Sample q F n A B P H U V X)
include r
lemma outputs_mean (g : Ready q) :
    Interval.avg n (fun i => orbit q F A (center n i)) ≤
      F.f (q.right A (B+(P+H)))+q.bf^2*(diam q*‖A‖)^2/2 := by
  let x := q.right A (B+(P+H))
  have h : ∀ i, i < n → orbit q F A (center n i) ≤
      (F.f x+q.bf^2*(diam q*‖A‖)^2/2)+q.bf*⟪F.g x,shifts q F A n i-H⟫ := by
    intro i hi
    rw [orbit,r.gradient]
    have hh := (le_abs_self _).trans
      (quadratic F x (q.right A (B+(P+shifts q F A n i))))
    have hd : q.right A (B+(P+shifts q F A n i))-x=
        q.bf • (shifts q F A n i-H) := right_sub _ _ _ _ _ _
    rw [hd,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hh
    change F.f (q.right A (B+(P+shifts q F A n i))) ≤ _
    linarith only [hh,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (r.variation g hi) 2) (sq_nonneg q.bf)]
  have hh := avg_mono h
  rw [avg_add n (fun _ => F.f x+_),avg_const r.pos,avg_mul,avg_inner,
    avg_sub,avg_const r.pos,r.avg,sub_self,inner_zero_right,mul_zero,add_zero] at hh
  exact hh

lemma output (g : Ready q) :
    midLoss q F A B n ≤ raw q F A B P H+scatter q*‖A‖^2 := by
  unfold midLoss raw outputs
  rw [show orbit q F A 0=F.f (q.right A (B+P)) by rw [orbit,point_zero,r.t]]
  unfold Plan.mean scatter
  linarith only [mul_le_mul_of_nonneg_left (r.outputs_mean g) g.βp]
end Sample

end PL01.Family.Coin.Seeds.Interval
