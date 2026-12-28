import Papers.SeedFees
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle
variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

def bill (q : Plan) (F : Smooth E) (A B P H x : E) :=
  q.u*fee F x 0+(q.v-q.M)*fee F x (q.siteB A)+q.a*outputs q A B P H (fee F x)+
    (q.M-q.β)*fee F x (q.siteT A)+q.β*fee F x (q.siteR A)

lemma Plan.mean_const (q : Plan) (x : ℝ) : q.mean x x x=x := by
  unfold mean; ring
lemma Plan.rest_const (q : Plan) (x : ℝ) : q.rest x x=x := by
  unfold rest; ring

namespace Run
variable (r : Run q F A B P H U V X)
include r

lemma walls (g : Good q) (m : Model q.D F) (x : E) :
    q.k*q.D*credit F x ≤ q.t*bill q F A B P H x+‖q.Z A B (q.mix U V X) P H‖^2 := by
  obtain ⟨v,hv,hf⟩ := m.slide g.hp x g.step
  have hc := g.mean_le (hf (q.left A B)) (hf (q.right A (B+P))) (hf (q.right A (B+(P+H))))
  rw [Plan.mean_const,r.u,r.v,r.x] at hc
  have ha := mul_le_mul_of_nonneg_left (hf 0) g.u
  have hb := mul_le_mul_of_nonneg_left (hf (q.siteB A)) g.ω
  have ht := mul_le_mul_of_nonneg_left (hf (q.siteT A)) (sub_nonneg.mpr g.M)
  have hr := mul_le_mul_of_nonneg_left (hf (q.siteR A)) g.βp
  rw [r.a] at ha
  rw [r.b] at hb
  rw [r.t] at ht
  rw [r.r] at hr
  let Z := q.Z A B (q.mix U V X) P H
  have hh : q.sigma*(1-(1-q.step)^2)*credit F x ≤ bill q F A B P H x+⟪Z,v⟫ := by
    simp only [Z,Plan.sigma,bill,outputs,Plan.Z,Plan.mix,Plan.mean,
      inner_add_left,real_inner_smul_left] at hc ht hr ⊢
    linarith only [ha,hb,ht,hr,mul_le_mul_of_nonneg_left hc g.ap]
  have hy := sq_nonneg ‖Z-(q.t/2) • v‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hy
  have hn : ‖v‖^2 ≤ 2*q.step^2/q.D*credit F x := by
    rw [div_mul_eq_mul_div,le_div_iff₀ g.hp]
    linarith only [hv]
  rw [g.credit]
  change _ ≤ _+‖Z‖^2
  linarith only [hy,mul_le_mul_of_nonneg_left hn (sq_nonneg q.t),
    mul_le_mul_of_nonneg_left hh g.t.1.le]
end Run

end Coin.Seeds
end PL01.Family
