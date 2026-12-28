import Papers.NerineSupport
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
namespace Sample
variable (r : Sample q F n A B P H U V X)
include r

lemma walls (g : Ready q) (m : Model q.D F) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    q.k*q.D*credit F (point q A s) ≤
      q.t*(mainFees q F A B P H (point q A s)+q.M*(diam q*‖A‖)^2/4)+‖q.Z A B (q.mix U V X) P H‖^2 := by
  let x := point q A s
  obtain ⟨v,hv,hf⟩ := m.slide g.hp x g.step
  have hc := g.mean_le (hf (q.left A B)) (hf (q.right A (B+P))) (hf (q.right A (B+(P+H))))
  rw [Plan.mean_const,r.u,r.v,r.x] at hc
  have ha := mul_le_mul_of_nonneg_left (hf 0) g.u
  have hb := mul_le_mul_of_nonneg_left (hf (q.siteB A)) g.ω
  obtain ⟨ht',hr'⟩ := r.shared g m hs hf
  have ht := mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr g.M)
  have hr := mul_le_mul_of_nonneg_left hr' g.βp
  rw [r.a] at ha
  rw [r.b] at hb

  let Z := q.Z A B (q.mix U V X) P H
  have hh : q.sigma*(1-(1-q.step)^2)*credit F x ≤ mainFees q F A B P H x+q.M*(diam q*‖A‖)^2/4+⟪Z,v⟫ := by
    simp only [Z,Plan.sigma,mainFees,outputs,Plan.Z,Plan.mix,Plan.mean,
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
    mul_le_mul_of_nonneg_left hh g.t.le]
end Sample

end PL01.Family.Coin.Seeds.Interval
