import Papers.CloseInverse
/-! Paper II. Semialgebraicity of the exact rate is equivalent to rational K different from one. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

variable {p l : ℝ}

lemma known (hp : Scalar L R (fun _ => p)) (hl : Scalar L R (fun _ => l))
    (H : Interior p l) (e : Accept (param H).K) : Known L R (param H) :=
  ⟨hp.div (Scalar.one.sub hp),hl.neg.div (Scalar.one.sub hl),e⟩

lemma algebraic_formula (H : Interior p l) (kH : Known L R (param H)) (h : Scalar L R f) :
    Scalar L R (fun x => rate p l (f x)) := by
  refine (Scalar.branch (h.le .zero) ((Scalar.one.sub h).pow 2)
    ((kH.factor_def h).pow 2)).congr ?_
  intro x
  rw [rate,dite_eq_left H]

theorem rate_graph (H : Interior p l) (hn : 0<n) :
    Map poly (fun t => rate p l t^n) ↔ Accept (param H).K := by
  refine ⟨obstruction H hn,?_⟩
  intro e α R _ f hf
  have HH : Known poly R (param H) := known (.cst _) (.cst _) H e
  exact (algebraic_formula H HH hf).pow n

lemma scale (H : Interior p l) : (param H).K=√((p-l)/(p*(1-l))) := by
  unfold Param.K
  congr 1
  change (p/(1-p) + -l/(1-l))/(p/(1-p)) = _
  have hp := H.hp
  have hl := sub_pos.mpr (H.hl'.trans H.hp')
  have hk := sub_pos.mpr H.hp'
  field_simp;ring

theorem classification (H : Interior p l) (hn : 0<n) :
    Map poly (fun t => rate p l t^n) ↔ Accept (√((p-l)/(p*(1-l)))) := by
  rw [rate_graph H hn,scale H]

lemma best_scalar (H : Interior p l) (kH : Known L R (param H)) :
    Scalar L R (fun _ => bestStep p l) := by
  apply Scalar.implicit (A:=fun _ h => ∀ t, rate p l h ≤ rate p l t)
  · apply Good.all
    exact (algebraic_formula H kH.fst.fst (Scalar.snd L R).fst).le
      (algebraic_formula H kH.fst.fst (Scalar.snd L _))
  · intro _ t
    by_cases he : t=bestStep p l
    · rw [he]
    exact (optimal_step H.valid he).le
  intro _ h e
  exact Classical.byContradiction fun he => (optimal_step H.valid (Ne.symm he)).not_ge (e _)

end Rates

end PL01.Family.RealSigns
