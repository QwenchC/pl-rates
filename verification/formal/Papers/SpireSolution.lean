import Papers.SpireStable
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {U V H X Y : Row N} {M D R O : Mat N} {A : Jet (Ix N)} {p q : Ix N}
variable {B : Slot N} {e : State N} {w₀ : Word (free N k)}

structure Germ (N k : ℕ) where
  block : ℝ → Slot N
  row : ℝ → Jet (Ix N)
  hn : 2≤N
  hk : k<N
  analytic : ContDiffAt ℝ ω block 0
  varies : Varies row 0
  initial_eq : block 0=initial N
  data : Stage (initial N) (row 0)
  points : ∀ᶠ δ in 𝓝[>] (0:ℝ),Point k δ (block δ) (row δ)

theorem germ (hn : 2≤N) (hk : k<N) : Nonempty (Germ N k) := by
  obtain ⟨w,e,_,he,hc,h⟩ := analytic_system hn hk
  let v := fun t => pieceArc k w (e t) (e t).1.2
  have ht : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 (initialPt N k)) := by
    rw [←he]
    exact hc.continuousAt.continuousWithinAt.tendsto
  refine ⟨fun t => (e t).1.2,v,hn,hk,hc.fst.snd,?_,by rw [he];rfl,
    by unfold v;rw [he];exact branch_origin hn hk w,?_⟩
  · have ha := local_arc hn hk w
    rw [←he] at ha
    exact ⟨ha.t.comp (f:=e) 0 hc,fun i => (ha.v i).comp (f:=e) 0 hc,
      fun i => (ha.d i).comp (f:=e) 0 hc,ha.L.comp (f:=e) 0 hc,ha.len.comp (f:=e) 0 hc,
      fun i => (ha.path i).comp (f:=e) 0 hc,fun i => (ha.gap i).comp (f:=e) 0 hc,
      fun i => (ha.first i).comp (f:=e) 0 hc,fun i j => (ha.second i j).comp (f:=e) 0 hc⟩
  filter_upwards [ht.eventually (point_near hn hk w),h,self_mem_nhdsWithin] with x a b c
  exact a _ (mem_Ioi.mp c) b.1 b.2

theorem analytic_solution (hn : 2≤N) (hk : k<N) :
    ∃ (D M : ℝ → Mat N) (μ : ℝ → ℝ) (A : ℝ → Jet (Ix N)),
      AnalyticAt ℝ D 0 ∧ AnalyticAt ℝ M 0 ∧ AnalyticAt ℝ μ 0 ∧ Varies A 0 ∧
      D 0=base N ∧ M 0=seed N ∧ μ 0=(2*weight N)^2 ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ B, Point k δ B (A δ) ∧
        D δ=table B ∧ M δ=matrix B ∧ μ δ=mult B := by
  obtain ⟨R⟩ := germ hn hk
  refine ⟨fun t => table (R.block t),fun t => matrix (R.block t),fun t => mult (R.block t),
    R.row,(table_cda R.analytic).analyticAt,
    (matrix_cda R.analytic (by rw [R.initial_eq];exact (init_local (by omega)).pos)).analyticAt,
    (mult_cda R.analytic).analyticAt,R.varies,?_,?_,?_,?_⟩
  · simp only [R.initial_eq,table_initial]
  · simp only [R.initial_eq,matrix_initial]
  · simp only [R.initial_eq,mult_initial]
  exact R.points.mono fun _ h => ⟨_,h,rfl,rfl,rfl⟩

end PL01.Family.Coin.Fixed.Core.Star
