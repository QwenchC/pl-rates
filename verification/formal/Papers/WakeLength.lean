import Papers.WakeScalar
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

variable (K : Gram M G)
include K

variable (H : Aligned M δ I A) (L : Leg M δ I A h) (hd : 0<δ)
include H L hd

lemma test_speed (Z : E) :
    MonotoneOn (fun t => (fly M δ I A t).t*‖Z‖-⟪Z,motion δ G (fly M δ I A t)⟫)
      (Set.Icc (0:ℝ) h) := by
  apply rising
  intro t ht
  refine ⟨_,((time_d M δ I A t).mul_const ‖Z‖).sub (motion_d hd L.axis G Z t),?_⟩
  have he := K.norm (fly_unit H L.axis K.symmetric t)
  have hi := real_inner_le_norm Z (velocity G (fly M δ I A t))
  rw [he,mul_one] at hi
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hi (mul_pos hd (L.scale t ht)).le)

lemma travel (hx : x∈Set.Icc (0:ℝ) h) (hy : y∈Set.Icc (0:ℝ) h) (he : x≤y) :
    ‖motion δ G (fly M δ I A y)-motion δ G (fly M δ I A x)‖≤
      (fly M δ I A y).t-(fly M δ I A x).t := by
  let Z := motion δ G (fly M δ I A y)-motion δ G (fly M δ I A x)
  have hn := sub_nonneg.mpr ((L.inc hd).monotoneOn hx hy he)
  have hv : ‖Z‖^2≤((fly M δ I A y).t-(fly M δ I A x).t)*‖Z‖ := by
    have e : ⟪Z,motion δ G (fly M δ I A y)⟫-⟪Z,motion δ G (fly M δ I A x)⟫=‖Z‖^2 := by
      rw [←inner_sub_right]
      exact real_inner_self_eq_norm_sq _
    linarith only [e,test_speed K H L hd Z hx hy he]
  rcases (norm_nonneg Z).eq_or_lt with e|e
  · exact le_trans e.ge hn
  exact le_of_mul_le_mul_right (by rwa [←sq]) e

def bill (G : ι → E) (δ : ℝ) (A : Jet ι) (i : ι) :=
  A.t^2/2-⟪G i,motion δ G A⟫-δ^2*A.gap i

lemma bill_same (i : ι) (hx : 0≤x) :
    bill G δ (fly M δ I A x) i=bill G δ A i := by
  have h : ∀ t∈Set.Icc (0:ℝ) x,
      HasDerivAt (fun t => bill G δ (fly M δ I A t) i) 0 t := by
    intro t _
    have Ht := fly_unit H L.axis K.symmetric t
    convert! ((((time_d M δ I A t).pow 2).div_const 2).sub
      (motion_d hd L.axis G (G i) t)).sub ((gap_d hd L.axis i t).const_mul (δ^2)) using 1
    rw [velocity,K.apply_vec]
    linear_combination -δ*dilation M δ I A.t t*Ht.diff i
  simpa only [fly_zero] using still hx h

end PL01.Family.Coin.Fixed.Core.Saddle
