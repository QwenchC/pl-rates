import Papers.SailSelect
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {xs ys : List ι} {H : Vec ι}
variable {F : Finset ι}
variable [Nonempty ι]

variable {Y : ℝ → Input ι}

lemma Solver.extend (R : Solver U F H) (hY : ContDiffAt ℝ ω Y 0)
    (he : Y 0=refPt U H) :
    ∃ Z : ℝ → Jet ι,Varies Z 0 ∧ Z 0=R.row (refPt U H) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), R.row (Y t)=Z t := by
  have ha := R.center.fixed H R.center.bright
  have sel := R.proof.select R.center.selected hY (he.trans ha.symm)
  obtain ⟨j,hj,h₀,hc,h⟩ := sel
  change R.replies j (Y 0)=refPt U H at h₀
  let Z := fun t => patch U j (R.replies j (Y t))
  refine ⟨Z,?_,?_,?_⟩
  · have hb := R.center.patch_cda j
    rw [←h₀] at hb
    exact ⟨hb.t.comp (f:=fun t => R.replies j (Y t)) 0 hc,fun i => (hb.v i).comp (f:=fun t => R.replies j (Y t)) 0 hc,fun i => (hb.d i).comp (f:=fun t => R.replies j (Y t)) 0 hc,hb.L.comp (f:=fun t => R.replies j (Y t)) 0 hc,
      hb.len.comp (f:=fun t => R.replies j (Y t)) 0 hc,fun i => (hb.path i).comp (f:=fun t => R.replies j (Y t)) 0 hc,fun i => (hb.gap i).comp (f:=fun t => R.replies j (Y t)) 0 hc,
      fun i => (hb.first i).comp (f:=fun t => R.replies j (Y t)) 0 hc,fun i k => (hb.second i k).comp (f:=fun t => R.replies j (Y t)) 0 hc⟩
  · change patch U j (R.replies j (Y 0))=_
    rw [h₀,Solver.row,R.start,patch,matched]
    exact branch_eq R.center.wt hj R.center.bright _ _
  have ht : Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 (refPt U H)) := by
    rw [←he];exact hY.continuousAt.continuousWithinAt.tendsto
  filter_upwards [h,ht.eventually R.global] with t ht h₁
  have hd := ht.2.1
  rw [←ht.1] at hd
  exact (h₁ _ hd).2.2

/-- The length equations remain solvable under all small variations of the
matrix, the prescribed positive gaps and the scale. Each analytic one-parameter
input selects a single analytic extension on a sufficiently small right interval. -/
theorem length_solution (R : Center U F H) :
    ∃ A : Input ι → Jet ι,
    (∀ᶠ x in 𝓝 (refPt U H),Route x.1.1 x.1.2 (Finset.univ \ F) (A x) ∧
       (symm x.1.1 → (A x).gap=pin F x.2)) ∧
    (∀ Y : ℝ → Input ι,ContDiffAt ℝ ω Y 0 → Y 0=refPt U H →
      ∃ Z : ℝ → Jet ι, Varies Z 0 ∧ Z 0=A (refPt U H) ∧
        ∀ᶠ t in 𝓝[>] (0:ℝ), A (Y t)=Z t) := by
  obtain ⟨S⟩ := R.solver
  exact ⟨S.row,S.path,fun _ => S.extend⟩

end PL01.Family.Coin.Fixed.Core.Saddle
