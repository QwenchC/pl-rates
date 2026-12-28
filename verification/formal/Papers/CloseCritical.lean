import Papers.KnownRate
/-! The critical branch and its inverse with the original boundary convention. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

lemma M_def (h : Scalar L R f) : Scalar L R (fun x => M (f x)) :=
  (Scalar.one.add (h.pow 2)).sqrt

namespace Known
variable (H : Known L R κ)
include H
lemma rad (h : Scalar L R f) : Scalar L R (fun x => radius κ (f x)) :=
  (H.b_def.add (h.pow 2)).sqrt
lemma rat (h : Scalar L R f) (k : Scalar L R g) :
    Scalar L R (fun x => ratio κ (f x) (g x)) := (H.rad h).div (H.rad k)
lemma rho_graph (h : Scalar L R f) : Scalar L R (fun x => rho κ (f x)) :=
  H.rat h (H.root_graph h)
lemma crit (h : Scalar L R f) : Scalar L R (fun x => critical κ (f x)) := by
  simp only [critical,ite_eq_right H.curved]
  have ht := H.target_graph h (H.root_graph h)
  have hK := ((H.n_def.mul (H.rho_graph h)).mul (M_def ht)).div (M_def h)
  exact (hK.sub .one).div H.m

lemma crit_inv (h : Scalar L R f) : Scalar L R (fun x => critSolve κ (f x)) := by
  let A (x : α) (y : ℝ) := if critical κ 0 ≤ f x ∧ f x < boundary κ
    then 0 ≤ y ∧ critical κ y=f x else y=0
  have hb := (H.crit .zero).le h |>.both (h.lt H.bd)
  apply Scalar.implicit (A:=A)
  · let y := Scalar.snd L R
    have hc := (Scalar.zero.le y).both ((H.fst.crit y).eq h.fst)
    exact ((hb.fst.both hc).either (hb.fst.neg.both (y.eq .zero))).iff fun z =>
      by unfold A;split <;> tauto
  · intro x
    unfold A
    split
    · next e => exact critSolve_spec κ e.1 e.2
    next e => simp [critSolve,e]
  intro x y e
  unfold A at e
  split at e
  · next eh =>
      exact (solve_critical κ eh.1 eh.2).unique (critSolve_spec κ eh.1 eh.2) e
  next eh => simp [critSolve,eh,e]
end Known

end Rates

end PL01.Family.RealSigns
