import Papers.ManyTurns
import Papers.RigidChart
/-! Analytic continuation excludes any local polynomial sign description, with arbitrary real coefficients. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}

variable {F : ℝ → ℝ} {A : ℝ → ℝ → Prop} {K : ℝ}

def Fragment (A : ℝ → ℝ → Prop) (F : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), A (sin t) (F t) ∧ ∀ y, A (sin t) y → F t=y

lemma no_graph (hf : ∀ t, AnalyticAt ℝ F t) (hi : ∀ t, (repeated F t).Infinite)
    (h : Fragment A F) : ¬ Good poly plane (fun z => A z.1.2 z.2) := by
  intro hg
  obtain ⟨S,H⟩ := isolated (P':=fun x y => A x.2 y) (R:=line) hg
  have he (p : Polynomial line) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      eval (F t) (atVar (point_at (sin t)) p)=0 → atVar (point_at (sin t)) p=0 := by
    let q := fun t => eval (F t) (atVar (point_at (sin t)) p)
    have hq : AnalyticOnNhd ℝ q univ := fun _ _ => analytic_plane (fun _ => analyticAt_sin) hf p _
    by_cases hz : ∃ᶠ t in 𝓝[≠] (0:ℝ), q t=0
    · have eq : q=(fun _ => 0) := hq.eq_of_frequently_eq analyticOnNhd_const hz
      apply Eventually.of_forall
      intro t _
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (hi t).mono
      rintro _ ⟨s,hs,rfl⟩
      rw [← hs]
      exact congrFun eq s
    exact ((not_frequently.mp hz).filter_mono (nhdsGT_le_nhdsNE 0)).mono fun _ hd h => (hd h).elim
  have hall := (eventually_all_finset S).mpr (fun p _ => he p)
  obtain ⟨t,ht,ha,hb⟩ := (hall.and h).exists
  obtain ⟨p,hp,hn,hu⟩ := H (point_at (sin t)) _ ha hb
  exact hn (ht p hp hu)

lemma no_id (h : Fragment A id) : ¬ Good poly plane (fun z => A z.1.2 z.2) :=
  no_graph (fun _ => analyticAt_id) repeated_id h

lemma no_cos (hK : Irrational K) (h : Fragment A (fun t => cos (K*t))) :
    ¬ Good poly plane (fun z => A z.1.2 z.2) :=
  no_graph (fun _ => analyticAt_cos.fun_comp (analyticAt_const.mul analyticAt_id))
    (repeated_cos hK) h

end PL01.Family.RealSigns
