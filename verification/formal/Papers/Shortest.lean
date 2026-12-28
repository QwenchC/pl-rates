import Papers.Arena
/-! Existence of a shortest constrained trajectory. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}

structure Best (P : Arena E ι) (δ : ℝ) (X : ℝ → E) (L : ℝ → ℝ) : Prop where
  pilot : Pilot P.T P.x X L
  hit : X P.T=P.y
  clears : P.Clear X δ
  least : ∀ Y M, Pilot P.T P.x Y M → Y P.T=P.y → P.Clear Y δ → L P.T ≤ M P.T

namespace Arena
omit [Fintype ι]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma finish (P : Arena E ι) : P.T ∈ Icc (0:ℝ) P.T := right_mem_Icc.mpr P.ht.le
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
lemma beginAt (P : Arena E ι) : (0:ℝ) ∈ Icc (0:ℝ) P.T := left_mem_Icc.mpr P.ht.le

lemma Route.fly (h : P.Route X δ) : Pilot P.T P.x X id := by
  refine ⟨h.1,rfl,?_⟩
  intro s hs t ht hst
  exact ⟨by simpa only [id,abs_of_nonneg (sub_nonneg.mpr hst)] using h.2.2.1 s hs t ht,le_rfl⟩

def Can (P : Arena E ι) (δ : ℝ) (Z : (ℝ → E) × (ℝ → ℝ)) :=
  Pilot P.T P.x Z.1 Z.2 ∧ Z.1 P.T=P.y ∧ P.Clear Z.1 δ

lemma closed_can (P : Arena E ι) (δ : ℝ) : IsClosed {Z | P.Can δ Z} := by
  apply isClosed_of_closure_subset
  intro Z h
  let A := {Z | P.Can δ Z}
  have get (B : Set ((ℝ → E) × (ℝ → ℝ))) (hc : IsClosed B) (hB : A ⊆ B) : Z ∈ B :=
    closure_minimal hB hc h
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · exact get {Y | Y.1 0=P.x} (isClosed_eq (by fun_prop) continuous_const) (fun _ h => h.1.start)
  · exact get {Y | Y.2 0=0} (isClosed_eq (by fun_prop) continuous_const) (fun _ h => h.1.init)
  · intro s hs t ht hst
    exact ⟨get {Y | ‖Y.1 t-Y.1 s‖ ≤ Y.2 t-Y.2 s}
      (isClosed_le (by fun_prop) (by fun_prop)) (fun _ h => (h.1.steps s hs t ht hst).1),
      get {Y | Y.2 t-Y.2 s ≤ t-s} (isClosed_le (by fun_prop) continuous_const)
        (fun _ h => (h.1.steps s hs t ht hst).2)⟩
  · exact get {Y | Y.1 P.T=P.y} (isClosed_eq (by fun_prop) continuous_const) (fun _ h => h.2.1)
  intro i t ht
  exact get {Y | P.slack i t (Y.1 t) ≤ δ}
    (isClosed_le (by unfold slack;fun_prop) continuous_const) (fun _ h => h.2.2 i t ht)

def crate (P : Arena E ι) :=
  {Y : ℝ → E | ∀ t, Y t ∈ closedBall (0:E) (‖P.x‖+P.T)} ×ˢ
  {L : ℝ → ℝ | ∀ t, L t ∈ Icc 0 P.T}

lemma Can.trim (h : P.Can δ (X,L)) :
    ∃ Z ∈ P.crate ∩ {Y | P.Can δ Y}, Z.2 P.T=L P.T := by
  let f : ℝ → ℝ := fun t => if t ∈ Icc 0 P.T then t else 0
  have idf (t : ℝ) (ht : t ∈ Icc 0 P.T) : f t=t := by simp only [f,ite_eq_left ht]
  have mem (t : ℝ) : f t ∈ Icc 0 P.T := by unfold f;split;assumption;exact P.beginAt
  change Pilot P.T P.x X L ∧ X P.T=P.y ∧ P.Clear X δ at h
  refine ⟨(X ∘ f,L ∘ f),⟨⟨?_,?_⟩,⟨⟨?_,?_,?_⟩,?_,?_⟩⟩,by simp [idf _ P.finish]⟩
  · intro t;simpa using h.1.bound (mem t)
  · intro t;exact ⟨(norm_nonneg _).trans (h.1.cost (mem t)).1,
      (h.1.cost (mem t)).2.trans (mem t).2⟩
  · simpa [idf _ P.beginAt] using h.1.start
  · simpa [idf _ P.beginAt] using h.1.init
  · intro s hs t ht hst
    simpa [idf _ hs,idf _ ht] using h.1.steps s hs t ht hst
  · simpa [idf _ P.finish] using h.2.1
  intro i t ht;simpa [idf _ ht] using h.2.2 i t ht

theorem shortest [ProperSpace E] (h : P.Route X δ) : ∃ Y M, Best P δ Y M := by
  have hc : IsCompact P.crate := (isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)).prod
    (isCompact_pi_infinite (fun _ => isCompact_Icc))
  have h0 : P.Can δ (X,id) := ⟨h.fly,h.2.1,h.2.2.2⟩
  obtain ⟨Z,hZ,_⟩ := h0.trim
  obtain ⟨Y,hY,hb⟩ := (hc.inter_right (P.closed_can δ)).exists_isMinOn ⟨Z,hZ⟩
    (f:=fun Y => Y.2 P.T) (by fun_prop)
  refine ⟨Y.1,Y.2,hY.2.1,hY.2.2.1,hY.2.2.2,?_⟩
  intro R L hR he hF
  have hr : P.Can δ (R,L) := ⟨hR,he,hF⟩
  obtain ⟨W,hW,h'⟩ := hr.trim
  exact (hb hW).trans_eq h'
end Arena

end PL01.Family.Interp.Billiard
