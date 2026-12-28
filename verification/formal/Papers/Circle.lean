import Papers.TraceRigid
/-! Exact trajectory on the closed contact interval, including a singular endpoint. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
open Anchor (bar)
variable {d : ℝ}

omit [Fintype ι] in
lemma Arena.Route.oneLip (h : P.Route X δ) : LipschitzOnWith 1 X (Icc 0 P.T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simpa only [NNReal.coe_one,one_mul,dist_eq_norm,Real.norm_eq_abs] using h.2.2.1 t ht s hs

def Fits (X Y : ℝ → E) (a b : ℝ) := ∀ t ∈ Icc a b, X t-X a=Y t-Y a

namespace Trace
variable (H : Trace P δ)
variable {A B : E × ℝ}
open scoped Classical
variable {Λ : Finset (E × ℝ)}
open Anchor (bar)
namespace Slide
variable {H : Trace P δ} (G : H.Slide A a b)
include G
variable [FiniteDimensional ℝ E]

lemma rigid_path (ho : Ortho x y)
    (hv : ∀ s ∈ Ioo a b, H.τ s < H.τ b → H.V s=velocity P.a P.l (H.D A) x y (H.τ s))
    (hu : u ∈ Ioo a b) (hw : v ∈ Ioo a b) (ht : H.τ u < H.τ b) (hq : H.τ v < H.τ b) :
    H.Y u-stroke P.a P.l (H.D A) x y (H.τ u)=H.Y v-stroke P.a P.l (H.D A) x y (H.τ v) := by
  wlog huv : u ≤ v generalizing u v
  · exact (this hw hu hq ht (le_of_not_ge huv)).symm
  apply (G.reg_curve ho hu hw hq).constant huv
  filter_upwards [H.jets] with s hj hs
  have hi := Ioo_subset_Ioo hu.1.le hw.2.le hs
  have hq' := (H.increasing (G.sub (Ioo_subset_Icc_self hi)) (G.sub (Ioo_subset_Icc_self hw))
      hs.2.le).trans_lt hq
  have J := hj (G.toMoving.open_in hi)
  have hy := J.follows (G.move s hi)
  rw [hv _ hi hq'] at hy
  simpa only [sub_self] using! hy.sub ((d_stroke (G.inner hi hq') x y).scomp s J.tau)

lemma curve : ∃ x y : E, Ortho x y ∧
    Fits H.X (stroke P.a P.l (H.D A) x y) (H.τ a) (H.τ b) := by
  obtain ⟨x,y,ho,hv⟩ := G.axis
  let F := stroke P.a P.l (H.D A) x y
  let R := fun t => H.X t-F t
  have ia := (H.range (G.sub (left_mem_Icc.mpr G.ord))).1
  have ib := (H.range (G.sub (right_mem_Icc.mpr G.ord))).2
  have hc : ContinuousOn R (Icc (H.τ a) (H.τ b)) :=
    (H.route.oneLip.continuousOn.mono (Icc_subset_Icc ia ib)).sub
      (stroke_cont _ _ _ _ _).continuousOn
  obtain ⟨q,hq⟩ := exists_between G.dur
  obtain ⟨v,hw,rfl⟩ := G.preimage hq
  have he (t) (ht : t ∈ Icc (H.τ a) (H.τ b)) : R t=R (H.τ v) := by
    have hc' := isClosed_Icc.isClosed_eq hc (continuousOn_const (c:=R (H.τ v)))
    have sub : Ioo (H.τ a) (H.τ b) ⊆ {s | s ∈ Icc (H.τ a) (H.τ b) ∧ R s=R (H.τ v)} := by
      intro s hs
      obtain ⟨u,hu,rfl⟩ := G.preimage hs
      exact ⟨Ioo_subset_Icc_self hs,G.rigid_path ho hv hu hw hs.2 hq.2⟩
    rw [← closure_Ioo G.dur.ne] at ht
    exact (closure_minimal sub hc' ht).2
  refine ⟨x,y,ho,fun t ht => ?_⟩
  have e : H.X t-F t=H.X (H.τ a)-F (H.τ a) :=
    (he _ ht).trans (he _ (left_mem_Icc.mpr G.dur.le)).symm
  change H.X t-H.X (H.τ a)=F t-F (H.τ a)
  rw [sub_eq_iff_eq_add.mp e]; abel

end Slide

end Trace

end PL01.Family.Interp.Billiard
