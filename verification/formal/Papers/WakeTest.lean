import Papers.WakeJoin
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

/-- X is δ times the displacement of the interpolation path from its endpoint.
T²/2 is the height at that endpoint. There is no hypothesis on X 0. -/
structure Test (G : ι → E) (δ T : ℝ) (H : Vec ι) (X : ℝ → E) : Prop where
  stop : X 1=0
  lip : ∀ u∈Set.Icc (0:ℝ) 1,∀ v∈Set.Icc (0:ℝ) 1,‖X u-X v‖≤T*|u-v|
  paid : ∀ u∈Set.Icc (0:ℝ) 1,∀ i,T^2/2*(1-u^2)≤δ^2*H i+⟪G i,X u⟫

lemma Band.short_abs (H : Band M G P a b) (hx : x∈Set.Icc a b) (hy : y∈Set.Icc a b) :
    ‖P y-P x‖≤|y-x| := by
  rcases le_total x y with e|e
  · exact (H.short x hx y hy e).trans (le_abs_self _)
  rw [norm_sub_rev,abs_sub_comm]
  exact (H.short y hy x hx e).trans (le_abs_self _)

theorem Route.feasible (R : Route M δ I A) (K : Gram M G) (hd : 0<δ)
    (hp : 0≤T) (ht : T≤A.t) : ∃ X, Test G δ T A.gap X := by
  obtain ⟨P,hP,he⟩ := R.band K hd
  let z := fun t : ℝ => A.t-T+T*t
  have hx (u) (hu : u∈Set.Icc (0:ℝ) 1) : z u∈Set.Icc 0 A.t :=
    ⟨add_nonneg (sub_nonneg.mpr ht) (mul_nonneg hp hu.1),
      by unfold z;linarith only [mul_le_of_le_one_right hp hu.2]⟩
  refine ⟨fun u => P A.t-P (z u),by simp [z],?_,?_⟩
  · intro u hu v hv
    rw [sub_sub_sub_cancel_left]
    apply (hP.short_abs (hx _ hu) (hx _ hv)).trans
    rw [show z v-z u=T*(v-u) by unfold z;ring,abs_mul,abs_of_nonneg hp,abs_sub_comm]
  intro u hu i
  have e := R.budget K hd i
  have h := hP.safe _ (hx u hu) i
  unfold z at h
  simp only [he,inner_sub_right]
  have h₁ := sub_nonneg.mpr ht
  have h₂ := sub_nonneg.mpr hu.2
  unfold z
  linarith only [e,h,mul_nonneg (mul_nonneg h₁ hp) h₂]

end PL01.Family.Coin.Fixed.Core.Saddle
