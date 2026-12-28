import Papers.HullGeometry
/-! Limit of contacts under uniform perturbation of the path and of the
right endpoint, including moving times. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}
variable {d δ : ℝ} {e : E} {Y : ℝ → E}
open PL01.Family.Interp.Flow (grid mesh zero)
open Arcs (ultralimit)
def Near (d : ℝ) (e : E) (δ T : ℝ) (X : ℝ → E) :=
  1 ≤ T ∧ T ≤ 1+δ ∧ Straight X (d/2) ∧ ∀ t ∈ Icc (0:ℝ) T, ‖X t-base d e t‖ ≤ δ

structure Scene (E : Type*) where
  T : ℝ
  X : ℝ → E
  P : E
  s : ℝ
  t : ℝ

structure Violates (a m d : ℝ) (e : E) (δ : ℝ) (R : Scene E) : Prop where
  trail : Trail a m R.T R.X
  close : Near d e δ R.T R.X
  bound : ‖R.P‖ ≤ (m+√(a*(a+m)))*R.T
  first : Contact a m R.T R.X R.P R.s
  last : Contact a m R.T R.X R.P R.t
  le : R.s ≤ R.t
  fail : a*(R.t^2-R.s^2) < m*‖R.X R.t-R.X R.s‖^2

def Stable (a m d : ℝ) (e : E) (δ : ℝ) :=
  ∀ T X, Trail a m T X → Near d e δ T X → Safe a m T X

variable {R : ℕ → Scene E} {f k : ℕ → ℝ}
namespace Violates
variable (H : ∀ n, Violates a m d e (time n) (R n))
include H

lemma T_limit : Tendsto (fun n => (R n).T) grid (𝓝 1) := by
  have h : Tendsto (fun n => 1+time n) grid (𝓝 (1:ℝ)) := by
    simpa using Flow.zero.const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (H n).close.1) (fun n => (H n).close.2.1)

lemma value (h : ∀ n, f n ∈ Icc (0:ℝ) (R n).T) (ht : Tendsto f grid (𝓝 t)) :
    Tendsto (fun n => (R n).X (f n)) grid (𝓝 (base d e t)) := by
  have hl : Tendsto (fun n => (R n).X (f n)-base d e (f n)) grid (𝓝 0) :=
    squeeze_zero_norm (fun n => (H n).close.2.2.2 _ (h n)) Flow.zero
  have h' := hl.add (((base_cont d e).tendsto _).comp ht)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using h'

lemma stamp (hp : Tendsto (fun n => (R n).P) grid (𝓝 P))
    (h : ∀ n, f n ∈ Icc (0:ℝ) (R n).T) (ht : Tendsto f grid (𝓝 t)) :
    Tendsto (fun n => offset (R n).P (gen a m (R n).X (f n))) grid
      (𝓝 (offset P (gen a m (base d e) t))) := by
  have hx := value H h ht
  simp only [off_eq,gen]
  exact (((ht.pow 2).const_mul a |>.div_const 2).add
    ((hx.norm.pow 2).const_mul (m/2))).sub (hp.inner hx)

lemma active (hp : Tendsto (fun n => (R n).P) grid (𝓝 P))
    (h : ∀ n, Contact a m (R n).T (R n).X (R n).P (f n)) (ht : Tendsto f grid (𝓝 t)) :
    Contact a m 1 (base d e) P t := by
  refine ⟨⟨ge_of_tendsto' ht (fun n => (h n).1.1),
    le_of_tendsto_of_tendsto' ht (T_limit H) (fun n => (h n).1.2)⟩,?_⟩
  intro q hq
  have h' (n) : q ∈ Icc (0:ℝ) (R n).T := ⟨hq.1,hq.2.trans (H n).close.1⟩
  exact le_of_tendsto_of_tendsto' (stamp H hp (fun n => (h n).1) ht)
    (stamp H hp (f:=fun _ => q) h' tendsto_const_nhds) (fun n => (h n).2 _ (h' n))

end Violates

end PL01.Family.Interp.CurveHull
