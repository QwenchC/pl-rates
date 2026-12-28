import Papers.CloseShort
/-! The unique short-branch inversion is definable with coefficients in the same ring. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

namespace Known
variable (H : Known L R κ)
include H

lemma clip (h : Scalar L R f) :
    Scalar L R (fun x => lowD κ (min (max (f x) 0) (root κ 0))) :=
  H.low_price ((h.max .zero).min (H.root_graph .zero)) fun _ =>
    ⟨le_min (le_max_right _ _) (root_pos κ le_rfl).le,min_le_right _ _⟩

lemma low_inv (h : Scalar L R f) : Scalar L R (fun x => lowSolve κ (f x)) := by
  let A (x : α) (y : ℝ) := if 0 < f x ∧ f x ≤ critical κ 0
    then y∈Ioc 0 (root κ 0) ∧ lowD κ (min (max y 0) (root κ 0))=f x else y=0
  have hb := Scalar.zero.lt h |>.both (h.le (H.crit .zero))
  have he (y : ℝ) (hy : y∈Ioc 0 (root κ 0)) : min (max y 0) (root κ 0)=y := by
    rw [max_eq_left hy.1.le,min_eq_left hy.2]
  apply Scalar.implicit (A:=A)
  · let y := Scalar.snd L R
    have hc := ((Scalar.zero.lt y).both (y.le (H.fst.root_graph .zero))).both
      ((H.fst.clip y).eq h.fst)
    exact ((hb.fst.both hc).either (hb.fst.neg.both (y.eq .zero))).iff fun z =>
      by unfold A;rw [mem_Ioc];split <;> tauto
  · intro x
    unfold A
    split
    · next e =>
        have hs := lowSolve_spec κ e.1 e.2
        rw [he _ hs.1]
        exact hs
    next e => simp [lowSolve,e]
  intro x y e
  unfold A at e
  split at e
  · next eh =>
      rw [he _ e.1] at e
      exact (solve_low κ eh.1 eh.2).unique (lowSolve_spec κ eh.1 eh.2) e
  next eh => simp [lowSolve,eh,e]

omit H in
lemma bound (κ : Param) (f : α → ℝ) (x : α) : lowSolve κ (f x)∈Icc 0 (root κ 0) := by
  by_cases e : 0 < f x ∧ f x ≤ critical κ 0
  · have he := (lowSolve_spec κ e.1 e.2).1
    exact ⟨he.1.le,he.2⟩
  rw [lowSolve,dite_eq_right e]
  exact ⟨le_rfl,(root_pos κ le_rfl).le⟩

lemma factor_def (h : Scalar L R f) : Scalar L R (fun x => factor κ (f x)) := by
  have hd := h.sub .one
  have h0 := H.crit .zero
  have hs := H.low_value (H.low_inv hd) (bound κ _)
  have hc := H.rho_graph (H.crit_inv hd)
  have h1 := Scalar.one.sub ((H.a.div (Scalar.one.add H.a)).mul h)
  exact Scalar.branch (h.le .one) h1 (Scalar.branch (hd.lt h0) hs (Scalar.branch (hd.lt H.bd) hc hd))

end Known

end Rates

end PL01.Family.RealSigns
