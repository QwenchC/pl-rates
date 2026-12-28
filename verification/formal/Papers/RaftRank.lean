import Papers.RaftSpace
open Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery
open Oracle Interp
set_option maxHeartbeats 1800000
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {p H k Q : ℝ}

/-- All three regimes stated using the algebraic rank of the real vector
space, including Hilbert spaces of infinite dimension. -/
def ExactRank (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p H q : ℝ) : Prop :=
  (6≤Module.rank ℝ E → IsLeast (Dual.risks E p H (fun _ => True)) q) ∧
  (5≤Module.rank ℝ E → IsLeast (Dual.risks E p H (fun M => M []=0)) q) ∧
  (3≤Module.rank ℝ E → IsLeast (Dual.risks E p H SpanRule) q)

theorem by_rank {a R z w q d β δ : ℝ} {P T : Dual.Law a}
    (C : Dual.Certificate P T q d β δ) (B : Planar.Bridge a R z w)
    (ha : a=p/(1-p)) (hp : 0<p) (hu : p<1)
    (hH : 0<H) (hq : q*Planar.initial a R≤Planar.terminal a w z) :
    ExactRank E p H q := by
  subst a
  by_cases he : FiniteDimensional ℝ E
  · obtain ⟨ha,hb,hc⟩ := Planar.minimax (E:=E) C B hp hu hH hq
    unfold ExactRank
    rw [← Module.finrank_eq_rank]
    exact ⟨fun h => ha (by exact_mod_cast h),fun h => hb (by exact_mod_cast h),
      fun h => hc (by exact_mod_cast h)⟩
  obtain ⟨_,_,D⟩ := B.arbitrary hp hu hH hq
  exact ⟨fun _ => C.optimal hp hu hH _ trivial (fun M _ => D.infinite M he),
    fun _ => C.optimal hp hu hH _ rfl (fun M _ => D.infinite M he),
    fun _ => C.optimal hp hu hH _ (Dual.span_policy _ _ _) (fun M _ => D.infinite M he)⟩

namespace Slate
theorem exact_all (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hp : 0<p) (hu : p<1) (hH : 0<H) :
    ExactRank E p H (chosen p).Q := by
  obtain ⟨hr,ha⟩ := solution_all hp hu
  have h := hr.1.stationary
  exact by_rank h.certificate (Motion.High.complete hp hu) ha hp hu hH h.terminal.le
end Slate

end PL01.Family.TwoQuery
