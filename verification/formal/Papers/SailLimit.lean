import Papers.SailWeights
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

lemma dot_growth (V : Vec ι) (M : Grid ι) (J : Finset ι) (A : Jet ι) (h : ℝ) :
    dotV V (fly M 0 J A h).d=dotV V A.d+dotV V (impulse M J A)*h ∧
    dotV V (fly M 0 J A h).gap=dotV V A.gap+dotV V A.d*h+dotV V (impulse M J A)*(h^2/2) := by
  simp only [dotV,fly,impulse,shift_flat,moment_flat,sum_mul,←sum_add_distrib]
  constructor <;> exact sum_congr rfl fun i _ => by ring

lemma Route.cold_gap (H : Route M 0 I A) (hs : symm M) :
    dotV (coef M Finset.univ) A.d=mass M*A.len ∧
    dotV (coef M Finset.univ) A.gap=mass M*A.len^2/2 := by
  induction H with
  | start => simp [dotV,launch]
  | @step I J A h hist sub len leg ih =>
    have e : (fly M 0 J A h).len=A.len+h := by simp [fly]
    obtain ⟨he,hg⟩ := dot_growth (coef M Finset.univ) M J A h
    rw [e,he,hg,ih.1,ih.2,hist.impulse_sum hs J]
    constructor <;> ring

theorem Route.length_sq (H : Route M 0 I A) (hs : symm M) :
    A.len^2=2*dotV (coef M Finset.univ) A.gap/mass M := by
  rw [eq_div_iff H.mass_pos.ne']
  linarith only [(H.cold_gap hs).2]

lemma Route.cold_price (H : Route M 0 I A) :
    (∀ i,theta A i=coef M Finset.univ i) ∧
    (∀ i,A.first i=A.len*coef M Finset.univ i) ∧
    (∀ i j,A.second i j=A.len*speed M*coef M Finset.univ i*coef M Finset.univ j) := by
  have hp : 0< speed M := one_div_pos.mpr (sqrt_pos.mpr H.mass_pos)
  have e : ∀ i,theta A i=coef M Finset.univ i := by
    intro i
    rw [theta,H.cold.2.2,H.cold.2.1,launch]
    field_simp
  refine ⟨e,?_⟩
  clear e
  induction H with
  | start => simp [launch]
  | @step I J A h hist sub len leg ih =>
    obtain ⟨h₁,h₂⟩ := ih
    simp only [fly,mean_flat,moment_flat,zero_mul,add_zero,one_mul,
      hist.cold.2.1,hist.cold.2.2,h₁,h₂,launch]
    constructor
    · intro i
      field_simp
    intro i j
    field_simp

end PL01.Family.Coin.Fixed.Core.Saddle
