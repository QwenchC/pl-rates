import Papers.Closing
/-! Frame compactness and continuity of the primitive for positive parameter. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open Arcs (Chain pick ultralimit)
open scoped Classical
variable {F : Ultrafilter ℝ} {D : ℝ → ℝ → E} {A : E × ℝ} {S R : ℝ → ℝ}

variable {d : ℝ}

lemma stroke_joint (a l : ℝ) (hd : 0 < d) (x y : E) (t : ℝ) :
    ContinuousAt (fun p : ℝ × E × E × ℝ => stroke a l p.1 p.2.1 p.2.2.1 p.2.2.2)
      (d,x,y,t) := by
  have hn := (sqrt_pos.mpr hd).ne'
  by_cases h : l=0
  · simp only [stroke,ite_eq_left h]
    unfold PairTest.primitive PairTest.ordinate
    fun_prop (disch:=exact hn)
  simp only [stroke,ite_eq_right h]
  unfold velocity one two spin Anchor.gain Anchor.theta Anchor.bar
  fun_prop (disch:=exact hn)

lemma stroke_limit (a l : ℝ) (hd : 0 < d)
    (hr : Tendsto R F (𝓝 d)) (hx : Tendsto X F (𝓝 x)) (hy : Tendsto Y F (𝓝 y))
    (hs : Tendsto S F (𝓝 s)) :
    Tendsto (fun r => stroke a l (R r) (X r) (Y r) (S r)) F (𝓝 (stroke a l d x y s)) :=
  (stroke_joint a l hd x y s).tendsto.comp
    (hr.prodMk_nhds (hx.prodMk_nhds (hy.prodMk_nhds hs)))

lemma fixed_unit [FiniteDimensional ℝ E] (h : ∀ᶠ r in (F:Filter ℝ), ‖X r‖=1) :
    ∃ x, Tendsto X F (𝓝 x) ∧ ‖x‖=1 := by
  have hl := ultralimit (F:=F) (f:=X) (isCompact_closedBall (0:E) 1)
    (h.mono fun _ he => mem_closedBall.mpr (by rw [dist_zero_right,he]))
  exact ⟨_,hl,tendsto_nhds_unique hl.norm (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))⟩

lemma fixed_frame [FiniteDimensional ℝ E] (h : ∀ᶠ r in (F:Filter ℝ), Ortho (X r) (Y r)) :
    ∃ x y, Tendsto X F (𝓝 x) ∧ Tendsto Y F (𝓝 y) ∧ Ortho x y := by
  obtain ⟨x,hx,h1⟩ := fixed_unit (h.mono fun _ e => e.1)
  obtain ⟨y,hy,h2⟩ := fixed_unit (h.mono fun _ e => e.2.1)
  exact ⟨x,y,hx,hy,h1,h2,tendsto_nhds_unique (hx.inner hy)
    (tendsto_const_nhds.congr' (h.mono fun _ e => e.2.2.symm))⟩

def Window (T : ℝ) (F : Ultrafilter ℝ) (S R : ℝ → ℝ) :=
  ∀ᶠ i in (F:Filter ℝ), 0 ≤ S i ∧ S i ≤ R i ∧ R i ≤ T

lemma Window.start (h : Window T F S R) : ∀ᶠ i in (F:Filter ℝ), S i ∈ Icc (0:ℝ) T :=
  h.mono fun _ e => ⟨e.1,e.2.1.trans e.2.2⟩
lemma Window.stop (h : Window T F S R) : ∀ᶠ i in (F:Filter ℝ), R i ∈ Icc (0:ℝ) T :=
  h.mono fun _ e => ⟨e.1.trans e.2.1,e.2.2⟩

omit [Fintype ι] in
lemma Closing.at_time (C : Closing P F D X) (w : Window P.T F S R)
    (hs : Tendsto S F (𝓝 s)) (ht : Tendsto R F (𝓝 t)) (hu : u ∈ Icc s t) :
    ∃ B, Tendsto B F (𝓝 u) ∧ (∀ᶠ r in (F:Filter ℝ), B r ∈ Icc (S r) (R r)) ∧
      Tendsto (fun r => D r (B r)) F (𝓝 (X u)) := by
  obtain ⟨B,hb,hi⟩ := clip hs ht (w.mono fun _ h => h.2.1) hu
  exact ⟨B,hb,hi,C.moving ((w.and hi).mono fun _ h =>
    Icc_subset_Icc h.1.1 h.1.2.2 h.2) hb⟩

end PL01.Family.Interp.Billiard
