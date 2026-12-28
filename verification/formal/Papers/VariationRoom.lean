import Papers.VariationSet
/-! A uniform neighborhood of attainable endpoint and wall perturbations. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open BoundedContinuousFunction

lemma Pilot.normal_bound (h : Pilot P.T P.x X L) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, ∀ t ∈ Icc 0 P.T, ‖P.normal i (X t)‖ ≤ K := by
  obtain ⟨N,hn⟩ := (finite_range (fun i => ‖P.c i‖)).bddAbove
  refine ⟨P.l*(‖P.x‖+P.T)+(|N|+1),by have := P.hl;have := P.ht;positivity,?_⟩
  intro i t ht
  rw [Arena.normal]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg P.hl]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.bound ht) P.hl)
    ((hn (mem_range_self i)).trans (by linarith [le_abs_self N]))

lemma margins (H : Best P δ X L) {Z : ℝ → E} (h : P.Route Z 0) (hd : 0 < δ) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ Y M, Pilot P.T P.x Y M →
      ∀ j, P.lin X δ j (fun t => (1-q) • Z t+q • Y t) ≤ -(δ/2) := by
  obtain ⟨K,hk,hk'⟩ := H.pilot.normal_bound
  let B := K*(2*P.T)
  have hb : 0 < B := by have := P.ht;unfold B;positivity
  let q := δ/2/(B+δ)
  have hp : 0 < q := by unfold q;positivity
  have hq : q ≤ 1 := (div_le_one (by positivity : 0 < B+δ)).mpr (by linarith)
  have he : q*(B+δ)=δ/2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨q,hp,hq,?_⟩
  intro Y M hY j
  have ht := j.atTime
  have hh : P.lin X δ j Z ≤ -δ := (P.lin_le _ _ _ j).trans (by linarith [h.2.2.2 j.lab j.pt ht])
  have hz : P.lin X δ j Y ≤ B := by
    unfold Arena.lin
    apply add_le_of_nonpos_of_le (sub_nonpos.mpr (H.clears _ _ ht))
    exact (real_inner_le_norm _ _).trans (mul_le_mul (hk' _ _ ht)
      (close_estimate H.pilot hY ht) (norm_nonneg _) hk.le)
  rw [P.lin_avg _ _ _ _ _ (by ring : 1-q+q=1)]
  linarith only [he,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq),mul_le_mul_of_nonneg_left hz hp.le]

lemma room (H : Best P δ X L) {Z : ℝ → E} (h : P.Route Z 0)
    (hd : 0 < δ) (hlt : ‖P.y-P.x‖ < P.T) :
    (0,0,P.T+1) ∈ interior (changes P X L δ) := by
  obtain ⟨q,hp,hq,hq'⟩ := margins H h hd
  let R := min (q*(P.T-‖P.y-P.x‖)) (min (δ/2) 1)
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨R,lt_min (mul_pos hp (sub_pos.mpr hlt)) (lt_min (by positivity) zero_lt_one),?_⟩
  intro r hr
  rw [mem_ball,dist_eq_norm,Prod.norm_def,Prod.snd_sub,Prod.norm_def,Prod.fst_sub] at hr
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs,R,max_lt_iff,lt_min_iff] at hr
  have hu : ‖P.y+q⁻¹ • r.1-P.x‖ ≤ P.T := by
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div]
    linarith [(div_lt_iff₀ hp).mpr (by simpa only [mul_comm] using hr.1.1
      : ‖r.1‖ < (P.T-‖P.y-P.x‖)*q)]
  obtain ⟨Y,M,hY,he⟩ := chord P.ht hu
  have hZ := h.fly.mix hY (sub_nonneg.mpr hq) hp.le (by ring : 1-q+q=1)
  refine ⟨_,_,hZ,?_,?_,?_⟩
  · rw [h.2.1,he,smul_add,smul_inv_smul₀ hp.ne',← add_assoc,← add_smul,sub_add_cancel,
      one_smul,add_sub_cancel_left]
  · have hn := (norm_nonneg _).trans (H.pilot.cost P.finish).1
    have hh := (hZ.cost P.finish).2
    linarith [(abs_lt.mp hr.2.2.2.2).1]
  intro j
  have hj := norm_coe_le_norm r.2.1 j
  rw [Real.norm_eq_abs] at hj
  exact (hq' Y M hY j).trans (abs_lt.mp (hj.trans_lt hr.2.1.2.1)).1.le

end PL01.Family.Interp.Billiard
