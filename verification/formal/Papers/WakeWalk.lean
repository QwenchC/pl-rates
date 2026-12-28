import Papers.WakeGain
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

structure Band (M : Grid ι) (G : ι → E) (P : ℝ → E) (a b : ℝ) : Prop where
  short : ∀ x∈Set.Icc a b,∀ y∈Set.Icc a b, x≤y → ‖P y-P x‖≤y-x
  safe : ∀ x∈Set.Icc a b,∀ i,speed M^2/2≤x^2/2-⟪G i,P x⟫

lemma Band.attach {Q : ℝ → E} (H : Band M G P a b) (K : Band M G Q b c)
    (e : P b=Q b) :
    Band M G (fun x => if x≤b then P x else Q x) a c := by
  constructor
  · intro x hx y hy hxy
    by_cases h : y≤b
    · simp only [ite_eq_left h,ite_eq_left (hxy.trans h)]
      exact H.short x ⟨hx.1,hxy.trans h⟩ y ⟨hy.1,h⟩ hxy
    simp only [ite_eq_right h]
    by_cases h' : x≤b
    · rw [ite_eq_left h']
      have h₁ := H.short x ⟨hx.1,h'⟩ b ⟨hx.1.trans h',le_rfl⟩ h'
      have h₂ := K.short b ⟨le_rfl,(le_of_not_ge h).trans hy.2⟩ y
        ⟨le_of_not_ge h,hy.2⟩ (le_of_not_ge h)
      rw [e] at h₁
      have he := dist_triangle (Q y) (Q b) (P x)
      simp only [dist_eq_norm] at he
      linarith only [h₁,h₂,he]
    rw [ite_eq_right h']
    exact K.short _ ⟨le_of_not_ge h',hx.2⟩ _ ⟨le_of_not_ge h,hy.2⟩ hxy
  intro x hx i
  split
  next h => exact H.safe _ ⟨hx.1,h⟩ i
  next h => exact K.safe _ ⟨le_of_not_ge h,hx.2⟩ i

lemma first_band (hr : regular M Finset.univ) (hm : 0< mass M) (K : Gram M G) :
    ∃ P, Band M G P 0 (launch M).t ∧ P (launch M).t=motion δ G (launch M) := by
  let v := velocity G (launch M)
  have hn : ‖v‖=1 := K.norm (first_unit (δ:=δ) (I:=Finset.univ) hr hm)
  have he (i) : ⟪G i,v⟫=speed M := (K.apply_vec _ i).trans (first_act hr i)
  refine ⟨fun x : ℝ => (x-speed M) • v,⟨?_,?_⟩,by simp [motion,launch,evalVec]⟩
  · intro x _ y _ h
    rw [←sub_smul,norm_smul,Real.norm_eq_abs,hn,mul_one,sub_sub_sub_cancel_right,
      abs_of_nonneg (sub_nonneg.mpr h)]
  intro x _ i
  rw [real_inner_smul_right,he]
  linarith only [sq_nonneg (speed M-x)]

end PL01.Family.Coin.Fixed.Core.Saddle
