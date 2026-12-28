import Papers.TimedChain
import Family.ARoute
/-! Limits with moving times, on one common ultrafilter of positive slacks. -/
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

structure Closing (P : Arena E ι) (F : Ultrafilter ℝ) (D : ℝ → ℝ → E) (X : ℝ → E) : Prop where
  vanishes : Tendsto id F (𝓝 (0:ℝ))
  routes : ∀ᶠ r in (F:Filter ℝ), P.Route (D r) r
  point : ∀ t ∈ Icc (0:ℝ) P.T, Tendsto (fun i => D i t) F (𝓝 (X t))

omit [Fintype ι] in
lemma close_up [FiniteDimensional ℝ E] (h0 : Tendsto id F (𝓝 (0:ℝ)))
    (h : ∀ᶠ r in (F:Filter ℝ), P.Route (D r) r) : ∃ X, Closing P F D X := by
  let X (t) := limUnder (F:Filter ℝ) (fun r => D r t)
  refine ⟨X,h0,h,?_⟩
  intro t ht
  apply ultralimit (F:=F) (f:=fun r => D r t) (isCompact_closedBall P.x P.T)
  filter_upwards [h] with i hi
  rw [mem_closedBall,dist_eq_norm,← hi.1]
  apply (hi.2.2.1 0 P.beginAt t ht).trans
  rw [sub_zero,abs_of_nonneg ht.1];exact ht.2

namespace Closing
variable (C : Closing P F D X)
include C
omit [Fintype ι]

lemma route : P.Route X 0 := by
  refine ⟨tendsto_nhds_unique (C.point _ P.beginAt)
    (tendsto_const_nhds.congr' (C.routes.mono fun _ h => h.1.symm)),
    tendsto_nhds_unique (C.point _ P.finish)
    (tendsto_const_nhds.congr' (C.routes.mono fun _ h => h.2.1.symm)),?_,?_⟩
  · intro s hs t ht
    exact le_of_tendsto ((C.point _ ht).sub (C.point _ hs)).norm
      (C.routes.mono fun _ h => h.2.2.1 s hs t ht)
  intro i t ht
  have hc : Continuous (P.slack i t) := by unfold Arena.slack;fun_prop
  exact le_of_tendsto_of_tendsto ((hc.tendsto _).comp (C.point t ht)) C.vanishes
    (C.routes.mono fun _ h => h.2.2.2 i t ht)

lemma moving (hs : ∀ᶠ r in (F:Filter ℝ), S r ∈ Icc (0:ℝ) P.T)
    (ht : Tendsto S F (𝓝 t)) : Tendsto (fun r => D r (S r)) F (𝓝 (X t)) := by
  have h := isClosed_Icc.mem_of_tendsto ht hs
  have hd : Tendsto (fun r => D r (S r)-D r t) F (𝓝 0) := by
    refine squeeze_zero_norm' ((C.routes.and hs).mono fun _ h' => h'.1.2.2.1 _ h _ h'.2) ?_
    simpa only [sub_self,abs_zero] using (ht.sub (tendsto_const_nhds (x:=t))).abs
  simpa only [sub_add_cancel,zero_add] using hd.add (C.point t h)
end Closing

lemma clip (hs : Tendsto S F (𝓝 s)) (ht : Tendsto R F (𝓝 t))
    (hi : ∀ᶠ r in (F:Filter ℝ), S r ≤ R r) (hu : u ∈ Icc s t) :
    ∃ B : ℝ → ℝ, Tendsto B F (𝓝 u) ∧ ∀ᶠ r in (F:Filter ℝ), B r ∈ Icc (S r) (R r) := by
  refine ⟨fun r => max (S r) (min (R r) u),?_,hi.mono fun _ h =>
    ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩⟩
  simpa only [min_eq_right hu.2,max_eq_right hu.1] using
    hs.max (ht.min (tendsto_const_nhds (x:=u)))

end PL01.Family.Interp.Billiard
