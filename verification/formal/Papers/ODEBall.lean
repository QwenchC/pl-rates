import Papers.ODECut
/-! Global solutions on compact symmetric intervals for uniformly Lipschitz fields. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.ODESpan
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r t a b : ℝ} {f : ℝ → E → E} {y : ℝ → E} {x : E} {L : ℝ≥0}

omit [NormedSpace ℝ E] in
lemma lip_op (hf : LipschitzWith L (f t)) (he : f t 0=0) (x : E) :
    ‖f t x‖≤L*‖x‖ := by simpa [he] using hf.dist_le_mul x 0

lemma both (hd : ∀ t∈Icc (-r) r,HasDerivWithinAt y (f t (y t)) (Icc (-r) r) t)
    (hb : ∀ t∈Icc (-r) r,∀ v : E, ‖f t v‖≤a*‖v‖) (ha : 0≤a)
    (ht : t∈Icc (-r) r) : ‖y t‖ ≤ ‖y 0‖ * exp (a*r) := by
  rcases le_total 0 t with h|h
  · have hs : Icc 0 r ⊆ Icc (-r) r := Icc_subset_Icc_left (by linarith [ht.2])
    exact growth (f:=f) (fun t e => (hd t (hs e)).mono hs) (fun t e => hb t (hs e)) ha ⟨h,ht.2⟩
  have hm : MapsTo (fun x : ℝ => -x) (Icc 0 r) (Icc (-r) r) := by
    rintro v ⟨hv,hv'⟩
    exact ⟨by dsimp;linarith,by dsimp;linarith⟩
  have hh (v) (hv : v∈Icc 0 r) := (hd (-v) (hm hv)).scomp (h:=fun x : ℝ => -x) v
    (hasDerivAt_neg v).hasDerivWithinAt hm
  have hg := growth (t:=-t) (y:=fun x => y (-x)) (f:=fun v z => -f (-v) z)
    (fun v e => by simpa [Function.comp_def] using hh v e)
    (fun v e z => by simpa using hb (-v) (hm e) z) ha ⟨by linarith,by linarith [ht.1]⟩
  simpa using hg

structure Bound (f : ℝ → E → E) (r : ℝ) (L : ℝ≥0) : Prop where
  zero : ∀ t∈Icc (-r) r, f t 0=0
  cont : ∀ x, ContinuousOn (fun t => f t x) (Icc (-r) r)
  lip : ∀ t∈Icc (-r) r, LipschitzWith L (f t)

lemma Bound.truncated (h : Bound f r L) (hb : 0<b) :
    Bound (fun t v => trunc b (f t v)) r (2*L) where
  zero t ht := by rw [h.zero t ht];exact trunc_fix hb (by simpa using hb.le)
  cont x := (trunc_lip hb).continuous.comp_continuousOn (h.cont x)
  lip t ht := (trunc_lip hb).comp (h.lip t ht)

variable [CompleteSpace E]

theorem Bound.solve (h : Bound f r L) (hr : 0<r) (x : E) :
    ∃ y, y 0=x ∧ ∀ t∈Ioo (-r) r, HasDerivAt y (f t (y t)) t := by
  let b := (L:ℝ)*(‖x‖ * exp ((↑(2*L:ℝ≥0):ℝ)*r))+1
  have hb : 0<b := by unfold b;positivity
  let g (t : ℝ) (v : E) := trunc b (f t v)
  have H : Bound g r (2*L) := h.truncated hb
  let w : Icc (-r) r := ⟨0,by constructor <;> linarith⟩
  have flow : IsPicardLindelof g w x ⟨b*r,by positivity⟩ 0 ⟨b,hb.le⟩ (2*L) := by
    refine ⟨fun t ht => (H.lip t ht).lipschitzOnWith,fun v _ => H.cont v,
      fun _ _ _ _ => trunc_norm hb _,?_⟩
    simp [w]
    exact le_refl (b*r)
  obtain ⟨y,hy,hd⟩ := flow.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change y 0=x at hy
  refine ⟨y,hy,fun t ht => ?_⟩
  have hi := Ioo_subset_Icc_self ht
  have he := both hd (fun t e => lip_op (H.lip t e) (H.zero t e)) (NNReal.coe_nonneg _) hi
  rw [hy] at he
  have hfy : ‖f t (y t)‖≤b :=
    (lip_op (h.lip t hi) (h.zero t hi) _).trans ((mul_le_mul_of_nonneg_left he
      (NNReal.coe_nonneg L)).trans (le_add_of_nonneg_right zero_le_one))
  have der := (hd t hi).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  unfold g at der
  rwa [trunc_fix hb hfy] at der
end PL01.Family.ODESpan
