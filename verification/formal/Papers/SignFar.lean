import Papers.SignGerm
/-! Signs of univariate polynomials at both ends of the line. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}

open Asymptotics
lemma far [L.NeBot] (p : ℝ[X])
    (h : (fun t => eval t p) ~[L] fun t => p.leadingCoeff*t^p.natDegree)
    (ha : a≠0) (he : ∀ᶠ t in L, tint t=a) :
    ∀ᶠ t in L, hue p t=tint p.leadingCoeff*a^p.natDegree := by
  by_cases hp : p=0
  · simp [hp,hue]
  let b := tint p.leadingCoeff*a^p.natDegree
  have hn : b≠0 := mul_ne_zero (mt tint_eq.mp (mt leadingCoeff_eq_zero.mp hp)) (pow_ne_zero _ ha)
  have hb : ∀ᶠ t in L, tint (p.leadingCoeff*t^p.natDegree)=b :=
    he.mono fun t ht => by rw [tint_mul,tint_pow,ht]
  obtain ⟨t,ht⟩ := hb.exists
  have ht' : p.leadingCoeff*t^p.natDegree≠0 := mt tint_eq.mpr (fun e => hn (ht.symm.trans e))
  rcases ht'.lt_or_gt with u|u
  · have e := ht.symm.trans (tint_neg u)
    have h' : ∀ᶠ t in L, p.leadingCoeff*t^p.natDegree<0 := by
      filter_upwards [hb] with t f
      rcases lt_trichotomy (p.leadingCoeff*t^p.natDegree) 0 with h0|h0|h0
      · exact h0
      · exact (hn (f.symm.trans (tint_eq.mpr h0))).elim
      linarith [tint_pos h0]
    exact (h.eventually_neg h').mono fun _ w => (tint_neg w).trans e.symm
  have e := ht.symm.trans (tint_pos u)
  have h' : ∀ᶠ t in L, 0<p.leadingCoeff*t^p.natDegree := by
    filter_upwards [hb] with t f
    rcases lt_trichotomy (p.leadingCoeff*t^p.natDegree) 0 with h0|h0|h0
    · linarith [tint_neg h0]
    · exact (hn (f.symm.trans (tint_eq.mpr h0))).elim
    exact h0
  exact (h.eventually_pos h').mono fun _ w => (tint_pos w).trans e.symm

lemma large (p : ℝ[X]) : ∀ᶠ t in atTop, hue p t=tint p.leadingCoeff := by
  simpa using far p p.isEquivalent_atTop_lead (one_ne_zero)
    ((eventually_gt_atTop 0).mono fun _ h => tint_pos h)

lemma small (p : ℝ[X]) :
    ∀ᶠ t in atBot, hue p t=tint p.leadingCoeff*(-1)^p.natDegree :=
  far p p.isEquivalent_atBot_lead (by norm_num : (-1:ℝ)≠0)
    ((eventually_lt_atBot 0).mono fun _ h => tint_neg h)

end PL01.Family.RealSigns
