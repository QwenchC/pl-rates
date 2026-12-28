import Papers.SailMatrix
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

variable {Q : E → Grid ι} {P : E → Vec ι} {r : ℕ∞ω} {I : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
lemma product_cda {F : ι → E → ℝ} (h : ∀ i, ContDiffAt ℝ r (F i) x₀) (s : Finset ι) :
    ContDiffAt ℝ r (fun x => ∏ i ∈ s, F i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp;exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

lemma det_cda {M : E → Matrix ι ι ℝ}
    (h : ∀ i j, ContDiffAt ℝ r (fun x => M x i j) x₀) :
    ContDiffAt ℝ r (fun x => (M x).det) x₀ := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul (product_cda (fun i => h (σ i) i) _)

lemma part_cda (h : ContDiffAt ℝ r Q x₀) (I : Finset ι) (i j : ι) :
    ContDiffAt ℝ r (fun x => part (Q x) I i j) x₀ := by
  simp only [part,Matrix.of_apply]
  split
  · exact contDiffAt_pi.mp (contDiffAt_pi.mp h i) j
  exact contDiffAt_const

lemma regular.event (h : regular (Q x₀) I) (hc : ContDiffAt ℝ r Q x₀) :
    ∀ᶠ x in 𝓝 x₀, regular (Q x) I :=
  (det_cda (M:=fun x => part (Q x) I) (part_cda hc I)).continuousAt.eventually_ne h

@[fun_prop] lemma coef_cda (h : ContDiffAt ℝ r Q x₀) (hr : regular (Q x₀) I) :
    ContDiffAt ℝ r (fun x => coef (Q x) I) x₀ := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [coef,Pi.smul_apply,smul_eq_mul]
  refine ((det_cda (M:=fun x => part (Q x) I) (part_cda h I)).inv hr).mul ?_
  simp only [Matrix.cramer_apply]
  apply det_cda
  intro j k
  simp only [Matrix.updateCol_apply]
  split
  · exact contDiffAt_const
  exact part_cda h I j k

omit [DecidableEq ι] in
@[fun_prop] lemma total_cda (h : ContDiffAt ℝ r P x₀) :
    ContDiffAt ℝ r (fun x => total (P x)) x₀ := by
  unfold total
  exact ContDiffAt.sum fun i _ => contDiffAt_pi.mp h i

@[fun_prop] lemma weightI_cda (h : ContDiffAt ℝ r Q x₀) (hr : regular (Q x₀) I) :
    ContDiffAt ℝ r (fun x => weightI (Q x) I) x₀ :=
  total_cda (coef_cda h hr)

@[fun_prop] lemma mass_cda (h : ContDiffAt ℝ r Q x₀) (hr : regular (Q x₀) univ) :
    ContDiffAt ℝ r (fun x => mass (Q x)) x₀ :=
  weightI_cda h hr

end PL01.Family.Coin.Fixed.Core.Saddle
