import Papers.AsterBetaSpan
import Papers.AsterSigns
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual

lemma first_visible {a d c v : ℝ} {P T : Law a} (hd : 0<d) (hc : 0≤c)
    (hh : Coin.unit0-c • Coin.unit1∈Coin.visible P T d v)
    (hk : 0<Coin.atom P 1 1 ∨ Coin.unit1∈Coin.visible P T d v) :
    Coin.unit0∈Coin.visible P T d v := by
  let M := Coin.visible P T d v
  rcases hk with ha|hu
  · have hj : Coin.vertex P d ∈ M := Submodule.subset_span (Set.mem_insert _ _)
    have he : Coin.vertex P d=Coin.atom P 1 1 • (d • Coin.unit0+Coin.unit1) := by
      ext i;fin_cases i <;> simp [Coin.unit0,Coin.unit1,Coin.vertex]
    rw [he] at hj
    have hj' := unscale M ha.ne' hj
    have hp : 0<1+d*c := by positivity
    apply unscale M hp.ne'
    rw [show (1+d*c) • Coin.unit0=(Coin.unit0-c • Coin.unit1)+c • (d • Coin.unit0+Coin.unit1)
      by module]
    exact M.add_mem hh (M.smul_mem _ hj')
  simpa using M.add_mem hh (M.smul_mem c hu)

namespace Fit
variable (X : Fit)

def strictContact : Prop := X.g=0 ∨ X.β<X.l
lemma visible (h : X.strictContact) :
    Coin.unit0∈Coin.visible X.P X.T X.d (X.V/X.r) := by
  apply first_visible X.d_pos (div_nonneg X.next.x_pos.le (sq_nonneg X.b))
    (X.next.first_dir X.pos X.P X.d)
  rcases h with h|h
  · left
    rw [X.P_atom h,atom_only]
    exact X.gain
  exact .inr (X.next.last_dir X.pos X.P X.d h)

theorem profile (h : X.strictContact) : Nonempty (Coin.Profile X.P X.T X.d) := by
  obtain ⟨b,hb,hw⟩ := X.next.roll.lower X.pos
  exact Coin.profile X.pos X.next.normalized hb hw (X.next.roll.ramp 1).bounded
    (X.next.initial_atom X.pos 0) (X.next.psi_pos X.pos 2) (X.visible h)
end Fit

end PL01.Family.TwoQuery.Pattern
