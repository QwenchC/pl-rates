import Papers.Junction
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

def rootPos (a b c : ℝ) := (√(b^2+4*a*c)-b)/(2*a)
structure Root (a b c : ℝ) : Prop where
  ha : 0<a
  hc : 0≤c
  hb : c=0 → 0<b

variable {c : ℝ}
lemma root_identity (ha : 0<a) (h : 0≤b^2+4*a*c) :
    a*rootPos a b c^2+b*rootPos a b c=c := by
  unfold rootPos
  field_simp
  have he := sq_sqrt h
  rw [mul_comm 4 a] at he
  linarith only [he]

namespace Root
variable (H : Root a b c)
include H

lemma discr : 0<b^2+4*a*c := by
  rcases H.hc.eq_or_lt with e|e
  · have hb := H.hb e.symm
    rw [← e]
    simpa using sq_pos_of_pos hb
  have := H.ha
  positivity

lemma equation : a*rootPos a b c^2+b*rootPos a b c=c := root_identity H.ha H.discr.le

lemma slope : 0<2*a*rootPos a b c+b := by
  rw [rootPos,mul_div_cancel₀ _ (mul_pos (by norm_num) H.ha).ne',sub_add_cancel]
  exact sqrt_pos.mpr H.discr

lemma nn : 0≤rootPos a b c := by
  have ha := H.ha
  have he := sq_sqrt H.discr.le
  unfold rootPos
  apply div_nonneg _ (by positivity)
  apply sub_nonneg.mpr
  nlinarith [sqrt_nonneg (b^2+4*a*c),mul_nonneg ha.le H.hc]

lemma pos (hc : 0<c) : 0<rootPos a b c := by
  apply H.nn.lt_of_ne
  intro h
  have he := H.equation
  rw [← h] at he
  linarith

lemma at_zero (hc : c=0) : rootPos a b c=0 := by
  have := H.hb hc
  simp [rootPos,hc,sqrt_sq this.le]

lemma unique (hx : 0≤x) (he : a*x^2+b*x=c) : x=rootPos a b c := by
  by_cases hc : c=0
  · rw [H.at_zero hc]
    have := H.hb hc
    have := H.ha
    nlinarith [mul_nonneg H.ha.le (sq_nonneg x)]
  have h0 := H.pos (H.hc.lt_of_ne (Ne.symm hc))
  have h1 : 0<a*rootPos a b c+b := by
    apply pos_of_mul_pos_left _ h0.le
    linarith only [H.equation,H.hc.lt_of_ne (Ne.symm hc)]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-rootPos a b c)*(a*x+(a*rootPos a b c+b))=0 by
    linarith only [he,H.equation])).resolve_right
  exact (add_pos_of_nonneg_of_pos (mul_nonneg H.ha.le hx) h1).ne'

variable {A B C : ℝ → ℝ}
omit H in
lemma continuous (h : Root (A t) (B t) (C t)) (ha : ContinuousAt A t)
    (hb : ContinuousAt B t) (hc : ContinuousAt C t) :
    ContinuousAt (fun v => rootPos (A v) (B v) (C v)) t := by
  have := h.ha
  unfold rootPos
  fun_prop (disch:=positivity)

omit H in
lemma derivative (h : Root (A t) (B t) (C t)) (ha : HasDerivAt A a t)
    (hb : HasDerivAt B b t) (hc : HasDerivAt C c t) :
    ∃ v : ℝ, HasDerivAt (fun s => rootPos (A s) (B s) (C s)) v t ∧
      (2*A t*rootPos (A t) (B t) (C t)+B t)*v+
        a*rootPos (A t) (B t) (C t)^2+b*rootPos (A t) (B t) (C t)=c := by
  let F (s : ℝ) := rootPos (A s) (B s) (C s)
  have dp := ((hb.pow 2).add ((ha.const_mul 4).mul hc))
  have df : DifferentiableAt ℝ F t := by
    exact (((dp.sqrt h.discr.ne').sub hb).div (ha.const_mul 2)
      (mul_pos (by norm_num) h.ha).ne').differentiableAt
  have he := df.hasDerivAt
  have eqn : C =ᶠ[𝓝 t] (fun s => A s*F s^2+B s*F s) := by
    filter_upwards [ha.continuousAt.eventually (lt_mem_nhds h.ha),
      dp.continuousAt.eventually (lt_mem_nhds h.discr)] with s hs hu
    exact (root_identity hs (show 0<B s^2+4*A s*C s from hu).le).symm
  refine ⟨_,he,?_⟩
  have e := hc.unique (((ha.mul (he.pow 2)).add (hb.mul he)).congr_of_eventuallyEq eqn)
  norm_num [Pi.pow_apply,F] at e ⊢
  linarith only [e]
end Root
end PL01.Family.PG.Transfer
