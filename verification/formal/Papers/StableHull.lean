import Papers.NearBase
/-! The limiting reference has only harmless multiple contacts.
The inequality remains valid throughout an open tube. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.CurveHull
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a m t s u v b c p T K : ℝ} {S : Set (E × ℝ)} {P g x y z : E}
variable {w r : E × ℝ} {X : ℝ → E}
variable {d δ : ℝ} {e : E} {Y : ℝ → E}
open PL01.Family.Interp.Flow (grid mesh)
open Arcs (ultralimit)
variable {R : ℕ → Scene E} {f : ℕ → ℝ} {B : Scene E}
namespace Violates

lemma far (h : Violates a m d e δ B) (hm : 0 < m) :
    d/2 < B.t ∧ a*(B.t+B.s) < m*(B.t-B.s) := by
  have hs := h.first.1;have ht := h.last.1
  have hi := h.trail.moves _ _ hs.1 h.le ht.2
  have hf := h.fail.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi 2) hm.le)
  have hl := h.le.lt_of_ne (by intro he;rw [he] at hf;linarith)
  constructor
  · by_contra! he
    exact hl.ne (same h.trail.ha hm h.first h.last (h.close.2.2.1 _ _ hs.1 h.le he))
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr h.le)
  linarith

variable (H : ∀ n, Violates a m d e (time n) (R n))
include H

lemma time_point (h : ∀ n, f n ∈ Icc (0:ℝ) (R n).T) : ∃ t, Tendsto f grid (𝓝 t) :=
  ⟨_,ultralimit (F:=mesh) (f:=f) (isCompact_Icc (a:=0) (b:=2)) (Eventually.of_forall
    fun n => ⟨(h n).1,(h n).2.trans ((H n).close.2.1.trans (by linarith [time_lt n]))⟩)⟩

lemma separation (J : Ideal a m d e)
    (hs : Tendsto (fun n => (R n).s) grid (𝓝 s)) (ht : Tendsto (fun n => (R n).t) grid (𝓝 t)) :
    s<t := by
  have hl := le_of_tendsto_of_tendsto' hs ht fun n => (H n).le
  have h₁ := ge_of_tendsto' ht fun n => ((H n).far J.hm).1.le
  have h₂ := le_of_tendsto_of_tendsto' ((ht.add hs).const_mul a) ((ht.sub hs).const_mul m)
    fun n => ((H n).far J.hm).2.le
  apply hl.lt_of_ne
  intro he
  rw [he,sub_self,mul_zero] at h₂
  nlinarith [J.hd,J.ha]

lemma false_of_violates [FiniteDimensional ℝ E] (J : Ideal a m d e) : False := by
  let K := (m+√(a*(a+m)))*2
  have hb : ∀ᶠ i in grid, (R i).P ∈ closedBall (0:E) K := by
    apply Eventually.of_forall
    intro i
    rw [mem_closedBall,dist_zero_right]
    apply (H i).bound.trans
    have hm := J.hm
    exact mul_le_mul_of_nonneg_left ((H i).close.2.1.trans (by linarith [time_lt i]))
      (by positivity)
  have hp := ultralimit (F:=mesh) (f:=fun n => (R n).P) (isCompact_closedBall _ _) hb
  obtain ⟨s,hs⟩ := time_point H (f:=fun n => (R n).s) (fun n => (H n).first.1)
  obtain ⟨t,ht⟩ := time_point H (f:=fun n => (R n).t) (fun n => (H n).last.1)
  have hi := J.strict (active H hp (fun n => (H n).first) hs)
    (active H hp (fun n => (H n).last) ht) (separation H J hs ht)
  have hx := value H (fun n => (H n).first.1) hs
  have hy := value H (fun n => (H n).last.1) ht
  exact hi.not_ge (le_of_tendsto_of_tendsto' (((ht.pow 2).sub (hs.pow 2)).const_mul a)
    (((hy.sub hx).norm.pow 2).const_mul m) (fun n => (H n).fail.le))

end Violates

theorem stable [FiniteDimensional ℝ E] (ha : 0 < a) (hd : 0 < d) (hl : d < 1)
    (he : ‖e‖=1) (hg : m*(1-d)^2<a) : ∃ δ, 0 < δ ∧ Stable a m d e δ := by
  by_contra! hn
  have hv (n : ℕ) : ∃ R, Violates a m d e (time n) R := by
    have h := hn (time n) (time_pos n)
    unfold Stable Safe at h
    push Not at h
    obtain ⟨T,X,h1,h2,P,_,hp,s,t,hs,ht,hst,hv⟩ := h
    exact ⟨⟨T,X,P,s,t⟩,h1,h2,hp,hs,ht,hst,hv⟩
  choose R h using hv
  have hm : 0 < m := by
    by_contra! hm
    have vi := h 0
    exact vi.fail.not_ge ((mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg _)).trans
      (mul_nonneg ha.le (sub_nonneg.mpr (pow_le_pow_left₀ vi.first.1.1 vi.le 2))))
  exact Violates.false_of_violates h ⟨ha,hm,hd,hl,he,hg⟩

end PL01.Family.Interp.CurveHull
