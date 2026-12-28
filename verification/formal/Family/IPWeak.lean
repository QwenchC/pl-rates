import Family.IPWalk
/-! Simultaneous weak limits and passage of affine and quadratic constraints. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {X : ι → ℝ → E}

open Ultra UniformSpace

/-- One ultrafilter is used throughout, including for uncountable point sets. -/
def Weak (y : ℕ → E) (z : E) :=
  ∀ p : E, Tendsto (fun n => ⟪p,y n⟫) along (𝓝 ⟪p,z⟫)

theorem weak_limit {y : ℕ → E} {C : ℝ} (h : ∀ n, ‖y n‖ ≤ C) :
    ∃ z : E, Weak y z := by
  let H : Host E := { V := E, send := LinearIsometry.id }
  let A : ℕ → Host E := fun _ => H
  let u : Vec (Host.U A) := ⟨y,C,h⟩
  let B := Host.joint A
  let T := B.send.toContinuousLinearMap
  let q : B.V := (u : Space (Host.U A))
  refine ⟨ContinuousLinearMap.adjoint T q,fun p => ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_right T p q]
  change Tendsto _ along (𝓝 ⟪(Host.seq A p : Space (Host.U A)),(u : Space (Host.U A))⟫)
  rw [Completion.inner_coe]
  exact dot_tends (Host.seq A p) u

variable {y w : ℕ → E} {z v : E} {b : ℕ → ℝ} {r : ℝ}

omit [CompleteSpace E] in
lemma Weak.const (v : E) : Weak (fun _ => v) v := fun _ => tendsto_const_nhds

omit [CompleteSpace E] in
lemma Weak.sub (h : Weak y z) (k : Weak w v) :
    Weak (fun n => y n-w n) (z-v) := by
  intro p
  simp only [inner_sub_right]
  exact (h p).sub (k p)

omit [CompleteSpace E] in
lemma Weak.limit_le (h : Weak y z) (hr : Tendsto b along (𝓝 r))
    (hb : ∀ᶠ n in along, ‖y n‖ ≤ b n) : ‖z‖ ≤ r := by
  have hn : 0 ≤ r := ge_of_tendsto hr <| hb.mono fun i hi => (norm_nonneg _).trans hi
  rcases (norm_nonneg z).eq_or_lt with e | e
  · rw [← e];exact hn
  have h1 := le_of_tendsto_of_tendsto (h z) (hr.const_mul ‖z‖) <|
    hb.mono fun i hi => (real_inner_le_norm z (y i)).trans
      (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  rw [real_inner_self_eq_norm_sq,pow_two] at h1
  exact le_of_mul_le_mul_left h1 e

omit [CompleteSpace E] in
lemma Weak.eq (h : Weak y z) (k : Weak w v)
    (hb : ∀ᶠ n in along, y n=w n) : z=v := by
  have ht : ∀ᶠ n in along, ‖y n-w n‖ ≤ (0:ℝ) := by
    filter_upwards [hb] with i hi
    simp [hi]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((h.sub k).limit_le tendsto_const_nhds ht))

omit [CompleteSpace E] in
lemma Site.minor (s : Site E) (hm : m ≤ 0) (z v : E) :
    s.test m z+⟪s.g-m • (z-s.y),v-z⟫ ≤ s.test m v := by
  have he : v-s.y=z-s.y+(v-z) := by abel
  unfold Site.test
  rw [he,norm_add_sq_real,inner_add_right,inner_sub_left,real_inner_smul_left]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg ‖v-z‖)]

omit [CompleteSpace E] in
lemma Weak.pass (h : Weak y z) (hm : m ≤ 0) (s : Site E) (hr : Tendsto b along (𝓝 r))
    (hb : ∀ᶠ n in along, s.test m (y n) ≤ b n) : s.test m z ≤ r := by
  have hh := (h.sub (Weak.const z)) (s.g-m • (z-s.y))
  have h1 := le_of_tendsto_of_tendsto (hh.const_add (s.test m z)) hr <|
    hb.mono fun n hn => (s.minor hm z (y n)).trans hn
  simpa only [sub_self,inner_zero_right,add_zero] using h1

omit [CompleteSpace E] in
lemma Weak.coincide (h : Weak y z) (k : Weak w v) (hm : m < 0) (hr : Tendsto b along (𝓝 0))
    (hb : ∀ᶠ n in along, -m*‖y n-w n‖^2 ≤ b n) : z=v := by
  have hp := neg_pos.mpr hm
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  have he := (hr.div_const (-m)).sqrt
  rw [zero_div,sqrt_zero] at he
  apply (h.sub k).limit_le he
  filter_upwards [hb] with i hi
  exact le_sqrt_of_sq_le (by rw [le_div_iff₀ hp];linarith)
