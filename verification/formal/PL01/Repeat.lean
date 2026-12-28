import PL01.Block
/-! A single planar function attains the bound for every number of steps. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def axes : Axes Plane where
  e := !₂[1,0]
  u := !₂[0,1]
  en := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  un := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  eu := by norm_num [PiLp.inner_apply,Fin.sum_univ_two]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def step [CompleteSpace E] (F : Smooth E) (h : ℝ) (x : E) := x-h • F.g x

def Sharp (p h R : ℝ) : Prop :=
  ∃ (F : Smooth Plane) (x : Plane), PL F p ∧ (∀ u, 0 ≤ F.f u) ∧ (∃ u, F.f u = 0) ∧
    0 < F.f x ∧ ∀ n : ℕ, F.f ((step F h)^[n] x) = R^n*F.f x

def UpperBound.{v} (p h R : ℝ) : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Smooth E), PL F p → (∀ u, 0 ≤ F.f u) → ∀ x : E, ∀ n : ℕ,
      F.f ((step F h)^[n] x) ≤ R^n*F.f x

structure Exact.{v} (p h R : ℝ) : Prop where
  upper : UpperBound.{v} p h R
  sharp : Sharp p h R

lemma iterate_bound [CompleteSpace E] {R : ℝ} (hR : 0 ≤ R) {F : Smooth E} {h : ℝ}
    (one : ∀ x : E, F.f (step F h x) ≤ R*F.f x) (x : E) (n : ℕ) :
    F.f ((step F h)^[n] x) ≤ R^n*F.f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (one _).trans (mul_le_mul_of_nonneg_left ih hR)

namespace Pattern
variable {a d r : ℝ} (C : Pattern a d r) (D : Axes E)

def basis : ℕ → Axes E
  | 0 => D
  | n+1 => C.nextAxes (basis n)

lemma basis_sector (n : ℕ) : C.sector (C.basis D n) = C.sector D := by
  induction n with
  | zero => rfl
  | succ n ih => rw [basis,C.next_sector,ih]

def basePt : ℕ → E
  | 0 => 0
  | n+1 => C.lastPoint (C.basis D n) (basePt n) (r^n)

def gradAt (n : ℕ) := C.g (C.basis D n) (r^n)
def iteratePt (n : ℕ) := C.basePt D n+C.gradAt D n
def tangentPlane (n : ℕ) := supportSlope (C.basePt D n) (C.gradAt D n)

lemma tangentPlane_next (n : ℕ) : C.tangentPlane D (n+1) =
    C.q1 (C.basis D n) (C.basePt D n) (r^n) := by
  rw [tangentPlane,gradAt,basis,basePt,pow_succ']
  rfl

lemma step_relation (n : ℕ) :
    C.iteratePt D n-(1+d) • C.gradAt D n = C.iteratePt D (n+1) := by
  rw [iteratePt,iteratePt,gradAt,gradAt,basePt,basis,pow_succ']
  exact C.next_step _ _ (pow_pos C.rpos _)

def seg (n : ℕ) := C.block (C.basis D n) (C.basePt D n) (pow_pos C.rpos n)
lemma seg_start (n : ℕ) : (C.seg D n).start = (C.basePt D n,r^n) :=
  C.block_start _ _ _
lemma seg_end (n : ℕ) : (C.seg D n).finish = (C.basePt D (n+1),r^(n+1)) := by
  rw [seg,C.block_finish,basePt,pow_succ']

def chain : Segments E a r where
  pos := C.pos
  ratio := C.rpos
  ratio' := C.rlt
  V := C.sector D
  unit := ⟨_,C.in_sector_end D,D.Tnorm _⟩
  data n := (C.basePt D n,r^n)
  q := C.tangentPlane D
  block n := (C.seg D n).graph
  scale _ := rfl
  compact n := (C.seg D n).compact
  left n := by rw [← C.seg_start]; exact (C.seg D n).left
  right n := by rw [← C.seg_end]; exact (C.seg D n).right
  interval n u hu := by
    have hh := (C.seg D n).interval hu
    rw [C.seg_start,C.seg_end] at hh
    exact hh
  align n _ hu _ hv h := by
    have hh := (C.seg D n).align hu hv h
    rw [C.basis_sector D n] at hh
    exact hh
  tangent n u hu h q hm := by
    have hh : (C.seg D n).finish.2 < u.2 := by rw [C.seg_end];exact h
    have ht := (C.seg D n).tangent hu hh hm
    rw [C.basis_sector D n] at ht
    exact ht
  forward n := by
    rw [C.tangentPlane_next,← C.basis_sector D n]
    exact C.forward _ _ (pow_pos C.rpos n)
  start n _ hu := C.score_start _ _ (pow_pos C.rpos n) hu
  finish n _ hu := by
    rw [C.tangentPlane_next,basePt,pow_succ']
    exact C.score_finish _ _ (pow_pos C.rpos n) hu

variable [FiniteDimensional ℝ E] [CompleteSpace E]
def model := (C.chain D).trace.objective

lemma hit (n : ℕ) :
    (C.model D).g (C.iteratePt D n) = C.gradAt D n ∧
    (C.model D).f (C.iteratePt D n) = (r^n)^2/(2*a)+‖C.gradAt D n‖^2/2 :=
  (C.chain D).trace.at_score_min ((C.chain D).vertex n) ((C.chain D).contact n)

lemma value (n : ℕ) : (C.model D).f (C.iteratePt D n) =
    (r^2)^n*(1/(2*a)+(M C.z)^2/2) := by
  rw [(C.hit D n).2,gradAt,C.gnorm _ (pow_pos C.rpos n),
    ← pow_mul,← pow_mul, Nat.mul_comm n 2,pow_mul]
  ring

lemma trajectory (n : ℕ) : (PL01.step (C.model D) (1+d))^[n] (C.iteratePt D 0) = C.iteratePt D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,PL01.step,(C.hit D n).1,C.step_relation]

include C
theorem sharp : Sharp (a/(1+a)) (1+d) (r^2) := by
  refine ⟨C.model axes,C.iteratePt axes 0,(C.chain axes).trace.objective_pl,
    (C.chain axes).trace.objective_nn,?_,?_,?_⟩
  · obtain ⟨k,hk,he⟩ := (C.chain axes).endpoint
    exact ⟨k.1,(C.chain axes).trace.zero_at_end hk he⟩
  · rw [C.value]
    have ha := C.pos
    positivity
  · intro n
    rw [C.trajectory,C.value,C.value,pow_zero,one_mul]

theorem exact_rate : Exact (a/(1+a)) (1+d) (r^2) where
  upper := by
    intro E _ _ _ F hpl hf
    exact iterate_bound (sq_nonneg r) (fun x => C.step_bound hpl (hf x))
  sharp := C.sharp

#print axioms exact_rate
end Pattern
end PL01
