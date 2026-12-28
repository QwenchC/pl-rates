import Papers.SailFlight
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}
variable {Q : E → Grid ι} {P : E → Vec ι} {I : Finset ι}
variable {A : E → Jet ι} {D X T : E → ℝ}

structure Varies (A : E → Jet ι) (x : E) : Prop where
  t : ContDiffAt ℝ ω (fun e => (A e).t) x
  v : ∀ i, ContDiffAt ℝ ω (fun e => (A e).v i) x
  d : ∀ i, ContDiffAt ℝ ω (fun e => (A e).d i) x
  L : ContDiffAt ℝ ω (fun e => (A e).L) x
  len : ContDiffAt ℝ ω (fun e => (A e).len) x
  path : ∀ i, ContDiffAt ℝ ω (fun e => (A e).path i) x
  gap : ∀ i, ContDiffAt ℝ ω (fun e => (A e).gap i) x
  first : ∀ i, ContDiffAt ℝ ω (fun e => (A e).first i) x
  second : ∀ i j, ContDiffAt ℝ ω (fun e => (A e).second i j) x

omit [DecidableEq ι] in
lemma act_cda (hq : ContDiffAt ℝ ω Q x₀) (hp : ∀ i, ContDiffAt ℝ ω (fun e => P e i) x₀)
    (i : ι) : ContDiffAt ℝ ω (fun e => act (Q e) (P e) i) x₀ := by
  unfold act
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.mp (contDiffAt_pi.mp hq i) j).mul (hp j)

lemma speed_cda (hq : ContDiffAt ℝ ω Q x₀) (hr : regular (Q x₀) Finset.univ)
    (hm : 0< mass (Q x₀)) : ContDiffAt ℝ ω (fun e => speed (Q e)) x₀ :=
  contDiffAt_const.div ((mass_cda hq hr).sqrt hm.ne') (sqrt_pos.mpr hm).ne'

lemma launch_cda (hq : ContDiffAt ℝ ω Q x₀) (hr : regular (Q x₀) Finset.univ)
    (hm : 0< mass (Q x₀)) : Varies (fun e => launch (Q e)) x₀ := by
  have h := speed_cda hq hr hm
  have hp : 0< speed (Q x₀) := one_div_pos.mpr (sqrt_pos.mpr hm)
  exact ⟨h,fun i => h.mul (contDiffAt_pi.mp (coef_cda hq hr) i),
    fun _ => contDiffAt_const,contDiffAt_const.div h hp.ne',contDiffAt_const,
    fun _ => contDiffAt_const,fun _ => contDiffAt_const,fun _ => contDiffAt_const,
    fun _ _ => contDiffAt_const⟩

structure Axis (M : Grid ι) (I : Finset ι) (t : ℝ) : Prop where
  reg : regular M I
  wt : 0<weightI M I
  dn : 0<denom M I t

lemma Axis.fp {M : Grid ι} (h : Axis M I t) : 0<freq M I t := sqrt_pos.mpr (div_pos h.wt h.dn)

lemma denom_cda (hq : ContDiffAt ℝ ω Q x₀) (hr : regular (Q x₀) I)
    (ht : ContDiffAt ℝ ω T x₀) : ContDiffAt ℝ ω (fun e => denom (Q e) I (T e)) x₀ :=
  contDiffAt_const.sub ((weightI_cda hq hr).mul (ht.pow 2))

lemma freq_cda (hq : ContDiffAt ℝ ω Q x₀) (ht : ContDiffAt ℝ ω T x₀)
    (h : Axis (Q x₀) I (T x₀)) : ContDiffAt ℝ ω (fun e => freq (Q e) I (T e)) x₀ :=
  ((weightI_cda hq h.reg).div (denom_cda hq h.reg ht) h.dn.ne').sqrt (div_pos h.wt h.dn).ne'

lemma aimed_cda (hq : ContDiffAt ℝ ω Q x₀) (ha : Varies A x₀)
    (h : Axis (Q x₀) I (A x₀).t) (i : ι) :
    ContDiffAt ℝ ω (fun e => aimed (Q e) I (A e) i) x₀ :=
  ((contDiffAt_pi.mp (coef_cda hq h.reg) i).sub (((weightI_cda hq h.reg).mul ha.t).mul (ha.v i))).div
    (denom_cda hq h.reg ha.t) h.dn.ne'

end PL01.Family.Coin.Fixed.Core.Saddle
