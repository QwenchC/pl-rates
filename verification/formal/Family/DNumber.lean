import Family.DSharp
import PL01.AtanCheck
/-! A monotone scalar equation for certified radial powers. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}


def scalar (p x : ℝ) := (1-p)*(1+x*arctan x)-(1+p)*x^2

lemma decreases (hp : 0 ≤ p) (hp' : p < 1) : StrictAntiOn (scalar p) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (by unfold scalar;fun_prop)
  intro x hx
  have h : 0 < x := interior_subset hx
  have hi := ((((hasDerivAt_id' x).mul (hasDerivAt_arctan x)).const_add 1).const_mul
    (1-p)).sub (((hasDerivAt_id' x).pow 2).const_mul (1+p))
  change HasDerivAt (scalar p) _ x at hi
  rw [hi.deriv]
  have hj : x*(1/(1+x^2)) < x := by
    field_simp
    nlinarith
  have hk := (PL01.Numeric.small_atan h.le).2
  norm_num at hj ⊢
  linarith only [mul_lt_mul_of_pos_left hj (sub_pos.mpr hp'),
    mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hp'.le),mul_nonneg hp h.le]

lemma recover (hc : Critical p c) :
    ∃ x > 0, scalar p x=0 ∧ extent p c/c=(1+p)*(1+x^2)/2 := by
  have h := hc.1
  have h1 := hc.2.1
  let x := ordinate c/c
  have hx : 0 < x := div_pos (sqrt_pos.mpr (by nlinarith)) h
  have he : arctan x=arccos c := by
    change arctan (√(1-c^2)/c)=_
    rw [←tan_arccos]
    exact arctan_tan (by linarith [arccos_nonneg c,pi_pos]) (arccos_lt_pi_div_two.mpr h)
  have hf : c^2*(1+x^2)=1 := by
    have hq : ordinate c^2=1-c^2 := sq_sqrt (by nlinarith)
    unfold x
    field_simp
    linarith
  have hh := hc.2.2
  refine ⟨x,hx,?_,?_⟩
  · apply mul_left_cancel₀ (sq_pos_of_pos h).ne'
    rw [scalar,he]
    have hd : x*c=ordinate c := div_mul_cancel₀ _ h.ne'
    unfold extent at hh
    rw [←hd] at hh
    linarith only [hh,congrArg (fun v => (1+p)*v) hf]
  rw [div_eq_iff h.ne']
  apply mul_left_cancel₀ h.ne'
  linarith only [hh,congrArg (fun v => (1+p)*v) hf]

lemma digit_bound {l h L H : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hc : Critical p c)
    (hl : 0 < l) (hh : 0 < h)
    (hs : 0 < scalar p l) (hs' : scalar p h < 0)
    (hL : L < (1+p)*(1+l^2)/2) (hH : (1+p)*(1+h^2)/2 < H) :
    L < extent p c/c ∧ extent p c/c < H := by
  obtain ⟨x,hx,hz,he⟩ := recover hc
  have hm := (decreases hp hp').antitoneOn
  have hx1 : l < x := lt_of_not_ge (fun h' => by
    have hi := hm (show x ∈ Ioi 0 from hx) (show l ∈ Ioi 0 from hl) h'
    linarith)
  have hx2 : x < h := lt_of_not_ge (fun h' => by
    have hi := hm (show h ∈ Ioi 0 from hh) (show x ∈ Ioi 0 from hx) h'
    linarith)
  rw [he]
  exact ⟨hL.trans (by gcongr),lt_trans (by gcongr) hH⟩


open PL01.Numeric

lemma lo (p x : ℝ) (n i : ℕ) (h : ok true n i 60=true) (hn : val n ≤ x)
    (hh : 0 ≤ (1-p)*x)
    (he : 0 < (1-p)*(1+x*((2:ℝ)^60*(val i-val i^3)))-(1+p)*x^2) :
    0 < scalar p x := by
  unfold scalar
  linarith only [he,mul_le_mul_of_nonneg_left (atan_lower h hn) hh]

lemma hi (p x : ℝ) (n i : ℕ) (h : ok false n i 60=true) (hn : x ≤ val n)
    (hh : 0 ≤ (1-p)*x)
    (he : (1-p)*(1+x*((2:ℝ)^60*val i))-(1+p)*x^2 < 0) :
    scalar p x < 0 := by
  unfold scalar
  linarith only [he,mul_le_mul_of_nonneg_left (atan_upper h hn) hh]
