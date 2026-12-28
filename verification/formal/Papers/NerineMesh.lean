import Papers.NerineFlux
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

lemma telescope (hn : 0 < n) (f : ℝ → ℝ) :
    avg n (fun i => f (edge n (i+1))-f (edge n i))=(f 1-f 0)/n := by
  rw [avg,Finset.sum_range_sub (fun i => f (edge n i))]
  have ht : (n:ℝ) ≠ 0 := by positivity
  simp [edge,div_self ht,div_eq_mul_inv,mul_comm]

def mesh (q : Plan) (n : ℕ) := q.L*diam q^2/(4*n)

namespace Sample
variable (r : Sample q F n A B P H U V X)
include r

lemma integral_estimate :
    flux q F A B 1 ≤ flux q F A B 0-diam q*⟪A,P+H⟫+diam q^2/(4*n)*‖A‖^2 := by
  have h := avg_mono (n:=n) (f:=fun i =>
      flux q F A B (edge n (i+1))-flux q F A B (edge n i))
    (g:=fun i => (diam q/(2*n))^2*‖A‖^2-(diam q/n)*⟪A,P+shifts q F A n i⟫)
    (fun i _ => flux_cell i (r.gradient (center n i)))
  rw [telescope r.pos,avg_sub,avg_const r.pos,avg_mul,avg_inner,
    avg_add,avg_const r.pos,r.avg] at h
  have hp : 0 < (n:ℝ) := by exact_mod_cast r.pos
  field_simp at h ⊢
  linarith only [h]

lemma retention (g : Ready q) (m : Model q.D F) :
    q.L/2*‖P+shift q F A 1‖^2 ≤
      q.L*(extra q F A+‖P‖^2/2-diam q*⟪A,P+H⟫)+mesh q n*‖A‖^2 := by
  have h := r.integral_estimate
  rw [flux_eq r.b (r.gradient 1),flux_eq r.b (s:=0)
    (show negGrad F (point q A 0)=B+P by rw [point_zero,r.t]),point_zero] at h
  have hz := m.fees g.hp (point q A 1) (q.siteB A)
  unfold extra mesh
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [mul_le_mul_of_nonneg_left h g.L.1,mul_nonneg g.L.1 hz]
end Sample

end PL01.Family.Coin.Seeds.Interval
