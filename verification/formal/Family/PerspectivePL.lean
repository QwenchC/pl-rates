import Family.Normal
/-! The global subgradient inequality for the tilted family. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Tilt
variable (K : Tilt)

def gap (s : ℝ) := K.C/K.den s-K.c
def dg (s : ℝ) := K.C*K.t/K.den s^2

theorem pos_equation {u : ℝ} (s : ℝ) (hu : 0 ≤ u) :
    2*(K.smoothF s u+K.val s u) = s^2+(K.b+K.p*u)^2/K.p+K.gap s*u^2 := by
  have hp := K.hp
  unfold smoothF val gap c
  rw [max_eq_left hu,min_eq_right hu]
  field_simp
  ring

theorem neg_equation {u : ℝ} (s : ℝ) (hu : u ≤ 0) :
    2*(K.smoothF s u+K.val s u) = s^2+(K.b+K.p*u)^2/K.p := by
  have hp := K.hp
  unfold smoothF val c
  rw [max_eq_right hu,min_eq_left hu]
  field_simp
  ring

theorem nonneg {s u : ℝ} (hs : s ≤ 1) (hv : u ≤ 1) : 0 ≤ K.smoothF s u + K.val s u := by
  have hp := K.hp
  have hb := K.bp
  rcases le_total 0 u with hu|hu
  · have h₁ : 0 ≤ (K.l*u+2*K.b)*u := by
      refine mul_nonneg ?_ hu
      rcases le_total K.l 0 with h|h
      · unfold b
        nlinarith [K.hw]
      · positivity
    unfold smoothF
    linarith only [K.val_nn hs u,h₁,sq_nonneg s,div_nonneg (sq_nonneg K.b) (by positivity : 0 ≤ 2*K.p)]
  · linarith only [K.neg_equation s hu,sq_nonneg s,div_nonneg (sq_nonneg (K.b+K.p*u)) hp.le]

lemma discriminant (s u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    0 ≤ (1-K.p)*s^2+2*K.b*(K.C-K.c)*u+(1+2*K.b+K.p)*K.C*K.t*s*u := by
  have hh : ((1+2*K.b+K.p)*K.C*K.t)^2 ≤ 4*(1-K.p)*(2*K.b*(K.C-K.c)) := by
    unfold b c
    linarith only [K.small]
  have hp := sub_pos.mpr K.h1
  have hc : 0 < K.C-K.c := sub_pos.mpr K.hC
  have hb := K.bp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(1-K.p) by positivity)
  linarith only [sq_nonneg (2*(1-K.p)*s+(1+2*K.b+K.p)*K.C*K.t*u),
    mul_le_mul_of_nonneg_right hh (sq_nonneg u),
    mul_nonneg (mul_nonneg (mul_nonneg hp.le hb.le) hc.le)
      (show 0 ≤ u-u^2 by nlinarith)]

lemma slack (s u : ℝ) (hs : s ≤ 1) (hu : 0 ≤ u) (hv : u ≤ 1) :
    0 ≤ (1-K.p)*s^2+s*K.dg s*u^2+(2*K.b+K.p*u)*K.gap s*u := by
  have hd := K.den_pos hs
  have hb := K.bp
  have hp := K.hp
  have ht := K.ht
  have hc := K.Cp
  have h1 := sub_pos.mpr K.h1
  have hC : 0 < K.C-K.c := sub_pos.mpr K.hC
  rcases le_total 0 s with hz|hz
  · have h' : 0 ≤ K.gap s := by
      unfold gap
      have h : K.C ≤ K.C/K.den s := by
        rw [le_div_iff₀ hd]
        unfold den
        nlinarith only [mul_nonneg (mul_nonneg hc.le ht.le) hz]
      linarith
    unfold dg
    positivity
  · have hden : 1 ≤ K.den s := by unfold den; nlinarith
    have g : K.C-K.c+K.C*K.t*s ≤ K.gap s := by
      unfold gap
      rw [le_sub_iff_add_le,le_div_iff₀ hd]
      unfold den
      linarith only [mul_nonneg hc.le (sq_nonneg (K.t*s))]
    have g' : K.dg s ≤ K.C*K.t := by
      unfold dg
      exact div_le_self (by positivity) (by nlinarith)
    have s1 := mul_le_mul_of_nonpos_left g' (mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg u))
    have s2 := mul_le_mul_of_nonneg_left g (show 0 ≤ (2*K.b+K.p*u)*u by positivity)
    have s3 := mul_nonneg (show 0 ≤ (1+K.p)*K.C*K.t*(-s) by
      have h := neg_nonneg.mpr hz; positivity) (show 0 ≤ u-u^2 by nlinarith)
    linarith only [K.discriminant s u hu hv,s1,s2,s3,
      mul_nonneg (mul_nonneg hp.le hC.le) (sq_nonneg u)]

theorem gradient_check {s u : ℝ} (hs : s ≤ 1) (hv : u ≤ 1) :
    2*K.p*(K.smoothF s u + K.val s u) ≤
      (s+K.ds s u)^2 + (K.l*u+K.b+K.du s u)^2 := by
  have hp := K.hp
  rw [mul_comm 2,mul_assoc]
  rcases le_total 0 u with hu | hu
  · rw [K.pos_equation s hu]
    have hd : K.ds s u = K.dg s*u^2/2 := by unfold ds dg; rw [max_eq_left hu];ring
    have he : K.l*u+K.b+K.du s u = K.b+K.p*u+K.gap s*u := by
      unfold du gap c
      rw [max_eq_left hu,min_eq_right hu]
      ring
    rw [hd,he,mul_add,mul_add,mul_div_cancel₀ _ hp.ne']
    linarith only [K.slack s u hs hu hv,sq_nonneg (K.dg s*u^2/2),sq_nonneg (K.gap s*u)]
  · rw [K.neg_equation s hu,mul_add,mul_div_cancel₀ _ hp.ne']
    unfold ds du c
    rw [max_eq_right hu,min_eq_left hu]
    linarith only [mul_nonneg (sub_nonneg.mpr K.h1.le) (sq_nonneg s)]

theorem data : K.prob.Data K.p K.l := by
  refine ⟨K.hp,K.lower,K.cvx,K.closed,fun x hx => K.nonneg hx.1 hx.2,?_⟩
  intro x hx v hv
  exact (K.gradient_check hx.1 hx.2).trans (K.norm_increase hx hv)

def opt : R2 := !₂[0,-K.b/K.p]

theorem min_zero : K.opt ∈ K.prob.D ∧ K.prob.F K.opt = 0 := by
  have hp := K.hp
  have hb := K.bp
  have hn : -K.b/K.p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le
  refine ⟨⟨show (0:ℝ) ≤ 1 by norm_num, hn.trans zero_le_one⟩,?_⟩
  change K.smoothF 0 (-K.b/K.p)+K.val 0 (-K.b/K.p) = 0
  have he := K.neg_equation 0 hn
  rw [mul_div_cancel₀ _ hp.ne',add_neg_cancel] at he
  norm_num at he
  linarith

end Tilt
end PL01.Family.PG
