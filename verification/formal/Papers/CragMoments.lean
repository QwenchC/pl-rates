import Papers.CragWeights
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

open Finset
namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ}

variable (D ρ)
def meanIdx := 1/D.b₀ ρ-1
def prob (i : D.Id) := ρ i*D.weight i/D.b₀ ρ
def center : Label := ∑ i,D.prob ρ i • D.label i

lemma idx_center : idx (D.center ρ)=avg ρ (fun i => D.weight i*D.J i)/D.b₀ ρ := by
  simp only [center,idx,J,avg,Prod.fst_sum,Prod.smul_fst,smul_eq_mul,prob,
    Finset.sum_div,div_mul_eq_mul_div,mul_assoc]
lemma height_center : Mean.height (D.center ρ)=avg ρ D.slow/D.b₀ ρ := by
  simp only [center,Mean.height,fee,slow,avg,Prod.fst_sum,Prod.snd_sum,Prod.smul_snd,Prod.smul_fst,
    smul_eq_mul,prob,Finset.sum_div,div_mul_eq_mul_div,mul_assoc]
lemma price_center : Mean.price (D.center ρ)=avg ρ D.pay/D.b₀ ρ := by
  simp only [center,Mean.price,P,pay,avg,Prod.fst_sum,Prod.snd_sum,Prod.smul_snd,Prod.smul_fst,
    smul_eq_mul,prob,Finset.sum_div,div_mul_eq_mul_div,mul_assoc]
lemma rad_center : Mean.radius (D.center ρ)=D.Rbar ρ/D.b₀ ρ := by
  simp only [center,Mean.radius,R₀,Rbar,alt,avg,Prod.fst_sum,Prod.snd_sum,Prod.smul_snd,Prod.smul_fst,
    smul_eq_mul,prob,Finset.sum_div,div_mul_eq_mul_div,mul_assoc]

lemma score_center (x : ℝ) :
    avg ρ (D.score ρ x)=D.b₀ ρ*x+avg ρ D.slow+D.b₀ ρ*avg ρ D.pay+D.Rbar ρ*D.Rbar ρ := by
  unfold score
  rw [avg_add,avg_add,avg_add,avg_right,avg_scale,avg_scale]
  rfl

variable {D ρ}
lemma reweight (h : Prob ρ) (hb : 0<D.b₀ ρ) : Prob (D.prob ρ) := by
  refine ⟨fun i => div_nonneg (mul_nonneg (h.pos _) (D.weight_mem _).1) hb.le,?_⟩
  rw [show (∑ i,D.prob ρ i)=D.b₀ ρ/D.b₀ ρ by rw [b₀,avg,sum_div];rfl]
  exact div_self hb.ne'

lemma center_mem (h : Prob ρ) (hb : 0<D.b₀ ρ) :
    D.center ρ∈closedConvexHull ℝ (D.menu.kept D.rows) :=
  convex_closedConvexHull.sum_mem (z:=D.label) (fun i _ => (reweight h hb).pos i)
     (reweight h hb).total (fun i _ => subset_closedConvexHull (D.label_mem i))

lemma mean_bound (h : Prob ρ) (hb : 0<D.b₀ ρ) :
    idx (D.center ρ)≤D.meanIdx ρ := by
  have he := h.compare (f:=fun i => D.weight i*D.J i) (g:=fun i => 1-D.weight i)
    (fun _ _ => D.idx_time _)
  rw [avg_sub,h.const] at he
  rw [D.idx_center,meanIdx,div_le_iff₀ hb,sub_mul,div_mul_cancel₀ _ hb.ne',one_mul]
  exact he

lemma mean_nonneg (h : Prob ρ) (hb : 0<D.b₀ ρ) : 0≤D.meanIdx ρ :=
  sub_nonneg.mpr ((le_div_iff₀ hb).mpr (by simpa using (D.avg_weight h).2))
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
