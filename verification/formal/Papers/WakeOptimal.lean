import Papers.WakeDual
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

variable {T : ℝ} {H : Vec ι} {X : ℝ → E}
variable {N : Grid ι}

def bound (δ : ℝ) (A : Jet ι) (N : Grid ι) (H : Vec ι) :=
  A.t/total A.first*(δ*dotV (theta A) H+charge N A/2)

variable (R : Route M δ I A) (hd : 0<δ) (hb : A.gap≠0)
include R hd hb

lemma Route.support (hs : symm M) : bound δ A M A.gap=A.t^2/2 := by
  have hp := R.total_pos hd hb
  rw [bound,R.equality hd hs]
  field_simp

lemma Route.global (G : ι → E) (hk : Gram N G)
    (hp : ∀ i,0≤coef M Finset.univ i) (ht : 0≤T) (K : Test G δ T H X) :
    T^2/2≤bound δ A N H := by
  have h₁ := R.total_pos hd hb
  have h₂ := R.tp hd
  have h := R.weak_dual (G:=G) (N:=N) (H:=H) (T:=T) (X:=X)
    ⟨hk,K,hd,ht,h₂⟩ hp
  rw [invoice,sub_nonneg] at h
  rw [bound,div_mul_eq_mul_div,le_div_iff₀ h₁]
  rw [div_mul_eq_mul_div,div_le_iff₀ h₂] at h
  rwa [mul_comm A.t]

theorem Route.exact_test (hk : Gram M G) (hp : ∀ i,0≤coef M Finset.univ i) (ht : 0≤T) :
    (∃ X,Test G δ T A.gap X) ↔ T≤A.t := by
  constructor
  · rintro ⟨X,K⟩
    have h := R.global hd hb G hk hp ht K
    rw [R.support hd hb hk.symmetric] at h
    exact le_of_sq_le_sq (by linarith only [h]) (R.tp hd).le
  exact R.feasible hk hd ht

omit R hd hb in
lemma Center.weight_pos {F : Finset ι} {U : Vec ι} (C : Center U F H) :
    ∀ᶠ x in 𝓝 (refPt U H),∀ i,0<coef x.1.1 Finset.univ i := by
  rw [eventually_all]
  intro i
  have h := contDiffAt_pi.mp (coef_cda (x₀:=refPt U H) (r:=ω) (Q:=fun x => x.1.1)
    (I:=Finset.univ) (by fun_prop) (regular_diag C.wt _)) i
  apply h.continuousAt.eventually (lt_mem_nhds ?_)
  simp [refPt,coef_diag C.wt,C.wt i]

omit R hd hb in
lemma Center.nontrivial {F : Finset ι} {U : Vec ι} (C : Center U F H) (hf : F.Nonempty) :
    ∀ᶠ x in 𝓝 (refPt U H),pin F x.2≠0 := by
  obtain ⟨i,hi⟩ := hf
  filter_upwards [(continuousAt_snd (p:=(refPt U H))).eventually (bright_near C.bright)]
    with x hx he
  exact (hx i hi).ne' (by simpa only [pin,ite_eq_left hi,Pi.zero_apply] using congrFun he i)

end PL01.Family.Coin.Fixed.Core.Saddle
