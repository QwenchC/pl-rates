import Family.AClosed
/-! Compact witnesses for any fixed depth of the finite formula. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]
open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


variable {κ : Type*} {F : Ultrafilter κ} {A X Y : κ → E} {S' T' : κ → ℝ}
    {J' : κ → ι → ℝ} {l : Filter κ} [l.NeBot]

omit [Fintype ι] in
lemma zero_limit (h : ∀ᶠ n in l, S' n=T' n ∧ X n=Y n ∧ At g (J' n) (S' n) (X n))
    (hj : Tendsto J' l (𝓝 H)) (hs : Tendsto S' l (𝓝 s)) (ht : Tendsto T' l (𝓝 t))
    (hx : Tendsto X l (𝓝 x)) (hy : Tendsto Y l (𝓝 y)) :
    s=t ∧ x=y ∧ At g H s x :=
  ⟨tendsto_nhds_unique hs (ht.congr' (h.mono fun _ h => h.1.symm)),
    tendsto_nhds_unique hx (hy.congr' (h.mono fun _ h => h.2.1.symm)),
    at_limit (h.mono fun _ h => h.2.2) hj hs hx⟩

lemma route_limit [ProperSpace E] (k : ℕ) (h : ∀ᶠ n in (F:Filter κ),
      Route g (J' n) b k (S' n) (T' n) (X n) (Y n))
    (h0 : ∀ᶠ n in (F:Filter κ), 0 ≤ S' n ∧ T' n ≤ b)
    (hj : Tendsto J' F (𝓝 H)) (hs : Tendsto S' F (𝓝 s)) (ht : Tendsto T' F (𝓝 t))
    (hx : Tendsto X F (𝓝 x)) (hy : Tendsto Y F (𝓝 y)) : Route g H b k s t x y := by
  induction k generalizing S' T' X Y s t x y with
  | zero => exact zero_limit h hj hs ht hx hy
  | succ k ih =>
    simp only [Route] at h
    rcases Ultrafilter.eventually_or.mp h with he|he
    · exact .inl (zero_limit he hj hs ht hx hy)
    obtain ⟨U,hu⟩ := pick he
    obtain ⟨V,hv⟩ := pick hu
    obtain ⟨M,hm⟩ := pick hv
    obtain ⟨N,hn⟩ := pick hm
    have hu' : ∀ᶠ i in (F:Filter κ), U i ∈ Icc 0 b ∧ V i ∈ Icc 0 b := by
      filter_upwards [h0,hn] with i hi hi'
      obtain ⟨h1,h2,h3,_⟩ := hi'
      exact ⟨⟨hi.1.trans h1,h2.trans (h3.trans hi.2)⟩,
        ⟨(hi.1.trans h1).trans h2,h3.trans hi.2⟩⟩
    have tu := ultralimit (F:=F) (f:=U) isCompact_Icc (hu'.mono fun _ h => h.1)
    have tv := ultralimit (F:=F) (f:=V) isCompact_Icc (hu'.mono fun _ h => h.2)
    have tm := ultralimit (F:=F) (f:=M) (isCompact_closedBall (0:E) b)
      (hn.mono fun i h => mem_closedBall.mpr (by rw [dist_zero_right];exact h.2.2.2.1))
    have tn := ultralimit (F:=F) (f:=N) (isCompact_closedBall (0:E) b)
      (hn.mono fun i h => mem_closedBall.mpr (by rw [dist_zero_right];exact h.2.2.2.2.1))
    have hmid := hn.mono (fun _ h => h.2.1)
    refine .inr ⟨_,_,_,_,le_of_tendsto_of_tendsto hs tu (hn.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto tu tv hmid,le_of_tendsto_of_tendsto tv ht (hn.mono fun _ h => h.2.2.1),
      le_of_tendsto tm.norm (hn.mono fun _ h => h.2.2.2.1),
      le_of_tendsto tn.norm (hn.mono fun _ h => h.2.2.2.2.1),?_,?_,?_⟩
    · exact ih (hn.mono fun _ h => h.2.2.2.2.2.1)
        ((h0.and hu').mono fun _ h => ⟨h.1.1,h.2.1.2⟩) hs tu hx tm
    · exact single_limit (hn.mono fun _ h => h.2.2.2.2.2.2.1) hmid hj tu tv tm tn
    · exact ih (hn.mono fun _ h => h.2.2.2.2.2.2.2)
        ((h0.and hu').mono fun _ h => ⟨h.2.2.1,h.1.2⟩) tv ht tn hy

omit [Fintype ι] in
lemma Route.same (k : ℕ) (h : At g H s x) : Route g H b k s s x x := by
  cases k with
  | zero => exact ⟨rfl,rfl,h⟩
  | succ => exact .inl ⟨rfl,rfl,h⟩

def Formula (g : ι → E) (H : ι → ℝ) (b : ℝ) :=
  ∃ x, Route g H b (2^Fintype.card ι) 0 b x 0

lemma necessity [ProperSpace E] (hb : 0 ≤ b) (h : Possible g H b D) : Formula g H b := by
  rcases hb.eq_or_lt with rfl|hp
  · refine ⟨0,Route.same _ ?_⟩
    have he := h.2 0 (show (0:ℝ) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)
    rw [h.1.1] at he;exact he
  let F := Ultrafilter.of (𝓝[>] (0:ℝ))
  have hf : (F:Filter ℝ) ≤ 𝓝[>] (0:ℝ) := Ultrafilter.of_le _
  have ho : ∀ᶠ r in (F:Filter ℝ),r ∈ Ioo 0 (b/2) :=
    hf (Ioo_mem_nhdsGT (by positivity))
  have hh : ∀ᶠ r in (F:Filter ℝ),∃ B X,Net g (relax H r) b (Icc 0 b) B X :=
    ho.mono fun _ hr => continuous_net h hp.le hr.1
  obtain ⟨A,ha⟩ := pick hh
  obtain ⟨X,hx⟩ := pick ha
  let P (r : ℝ) := X r r
  let Y (r : ℝ) := X r (b-r)
  have hm : ∀ᶠ r in (F:Filter ℝ), ‖P r‖ ≤ b ∧ ‖Y r‖ ≤ r := by
    filter_upwards [ho,hx] with r hr ht
    have hr' : r ≤ b := by linarith only [hr.2,hp]
    have hu := ht.lip r ⟨hr.1.le,hr'⟩ b ⟨hp.le,le_rfl⟩ hr'
    have hv := ht.lip (b-r) ⟨sub_nonneg.mpr hr',sub_le_self _ hr.1.le⟩
      b ⟨hp.le,le_rfl⟩ (sub_le_self _ hr.1.le)
    rw [ht.stop,sub_zero] at hu hv
    exact ⟨hu.trans (sub_le_self _ hr.1.le),by unfold Y;linarith only [hv]⟩
  have tp := ultralimit (F:=F) (f:=P) (isCompact_closedBall (0:E) b)
    (hm.mono fun r hr => mem_closedBall.mpr (by rw [dist_zero_right];exact hr.1))
  have ts : Tendsto (fun r => r) F (𝓝 (0:ℝ)) := tendsto_id'.mpr (hf.trans nhdsWithin_le_nhds)
  have tt : Tendsto (fun r => b-r) F (𝓝 b) := by simpa using ts.const_sub b
  have ty : Tendsto Y F (𝓝 0) :=
    squeeze_zero_norm' (hm.mono fun _ h => h.2) ts
  have tj : Tendsto (relax H) F (𝓝 H) :=
    tendsto_pi_nhds.mpr fun i => by simpa [relax] using ts.const_sub (H i)
  refine ⟨_,route_limit (F:=F) _ ?_ ?_ tj ts tt tp ty⟩
  · filter_upwards [ho,hx] with r hr htt
    exact htt.finite hr.1 (sub_lt_self b hr.1) (by linarith only [hr.2])
  exact ho.mono fun _ hr => ⟨hr.1.le,sub_le_self _ hr.1.le⟩
