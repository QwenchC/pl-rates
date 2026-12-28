import Papers.LedgerMid
/-! The two-point laws hold on the original physical clock. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
variable {A B C D : Entry E ι} {K : ℝ}

open scoped Classical
namespace Dual
variable (F : Dual P δ X L)
omit [Fintype ι] in
lemma active_bound (hk : ∀ i, ∀ q ∈ Icc 0 P.T, ‖P.normal i (X q)‖ ≤ K)
    (hs : s ∈ Icc (0:ℝ) P.T) (ht : t ∈ Icc (0:ℝ) P.T) (hst : s ≤ t) (i : ι) :
    (δ-P.slack i s (X s)-(K+P.a*P.T)*(t-s))*(F.mass t i-F.mass s i) ≤ 0 := by
  rcases (F.grows hst i).eq_or_lt with he|he
  · rw [he,sub_self,mul_zero]
  obtain ⟨q,hq,hq'⟩ := F.charged hs ht hst he
  have hq'' := Icc_subset_Icc hs.1 ht.2 hq
  have hi := real_inner_le_norm (P.normal i (X q)) (X q-X s)
  have hm := F.best.pilot.short hs hq''
  rw [abs_of_nonneg (sub_nonneg.mpr hq.1)] at hm
  have hi' := hi.trans (mul_le_mul (hk _ _ hq'') (hm.trans (show q-s ≤ t-s by linarith [hq.2]))
    (norm_nonneg _) ((norm_nonneg _).trans (hk i _ hq'')))
  have hf := P.tangent i q (X q) (X s)
  rw [hq',← neg_sub (X q) (X s),inner_neg_right] at hf
  have ha := P.hl.trans P.ha.le
  have htime : 0 ≤ P.a*(q^2-s^2) := mul_nonneg ha (sub_nonneg.mpr
    (pow_le_pow_left₀ hs.1 hq.1 2))
  have hw : P.slack i q (X s) ≤ P.slack i s (X s) := by
    unfold Arena.slack;linarith only [htime]
  apply mul_nonpos_of_nonpos_of_nonneg _ (sub_pos.mpr he).le
  linarith only [hf,hw,hi',mul_nonneg (div_nonneg P.hl (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg ‖-(X q-X s)‖),mul_nonneg (mul_nonneg ha P.ht.le) (sub_nonneg.mpr hst)]

variable [FiniteDimensional ℝ E]
def record (s : ℝ) : Entry E ι := (s,F.mass s,F.shaft s)
lemma step (hk : ∀ i, ∀ q ∈ Icc 0 P.T, ‖P.normal i (X q)‖ ≤ K)
    (hs : s ∈ Icc (0:ℝ) P.T) (ht : t ∈ Icc (0:ℝ) P.T) (hst : s ≤ t) :
    Step P X δ K (F.record s) (F.record t) :=
  ⟨hs.1,ht.2,hst,F.grows hst,F.drift_norm hs ht hst hk,
    F.active_bound hk hs ht hst,F.drift hs ht hst,fun _ hv => F.policy hk hs ht hst hv⟩

lemma first : stamp (F.record 0)=0 := by
  have hf (i : ι) : (flag i 0 : Readout ι P.T) = 0 := by
    ext j
    change (if i=j.lab ∧ j.pt<0 then (1:ℝ) else 0)=0
    rw [ite_eq_right (fun h => h.2.not_ge j.atTime.1)]
  simp [record,stamp,amount,mass,hf]
end Dual

omit [Fintype ι] in
lemma Best.extend (H : Best P δ X L) :
    ∃ Y : ℝ → E, Continuous Y ∧ Best P δ Y L := by
  let f := fun t : ℝ => max 0 (min t P.T)
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) P.T) : f t=t := by
    unfold f;rw [min_eq_left ht.2,max_eq_right ht.1]
  refine ⟨X ∘ f,H.pilot.cont.comp_continuous (by unfold f;fun_prop)
    (fun t => ⟨le_max_left _ _,max_le P.ht.le (min_le_right _ _)⟩),?_,?_,?_,H.least⟩
  · refine ⟨by simp [hf _ P.beginAt,H.pilot.start],H.pilot.init,?_⟩
    intro s hs t ht hst
    simpa only [Function.comp_apply,hf s hs,hf t ht] using H.pilot.steps s hs t ht hst
  · simp [hf _ P.finish,H.hit]
  intro i t ht;simpa only [Function.comp_apply,hf t ht] using H.clears i t ht

end PL01.Family.Interp.Billiard
