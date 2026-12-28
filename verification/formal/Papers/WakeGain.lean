import Papers.WakeLength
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

lemma Leg.shorten (L : Leg M δ I A h) (hx : x≤h) : Leg M δ I A x where
  axis := L.axis
  dir := L.dir
  drift := L.drift
  c _ hu := L.c _ (Set.Icc_subset_Icc_right hx hu)
  s _ hu := L.s _ (Set.Icc_subset_Icc_right hx hu)
  scale _ hu := L.scale _ (Set.Icc_subset_Icc_right hx hu)

lemma gap_growth (H : Route M δ I A) (sub : J⊆I) (L : Leg M δ J A h)
    (hs : symm M) (hd : 0<δ) (i : ι) :
    MonotoneOn (fun x => (fly M δ J A x).gap i) (Set.Icc 0 h) := by
  apply rising
  intro t ht
  have R := H.step sub ht.1 (L.shorten ht.2)
  exact ⟨_,gap_d hd L.axis i t,mul_nonneg (R.dnn hs i) (L.scale t ht).le⟩

lemma Route.gap_nn (H : Route M δ I A) (hs : symm M) (hd : 0<δ) (i : ι) : 0≤A.gap i := by
  induction H with
  | start => exact le_rfl
  | step prev sub he L ih =>
    have g := gap_growth prev sub L hs hd i (Set.left_mem_Icc.mpr he)
      (Set.right_mem_Icc.mpr he) he
    simp only [fly_zero] at g
    exact ih.trans g

lemma Route.speed_le (H : Route M δ I A) (hd : 0<δ) : speed M≤A.t := by
  induction H with
  | start => exact le_rfl
  | step _ _ he L ih => exact ih.trans (L.forward hd (Set.right_mem_Icc.mpr he))

lemma Route.tp (H : Route M δ I A) (hd : 0<δ) : 0<A.t :=
  lt_of_lt_of_le (one_div_pos.mpr (sqrt_pos.mpr H.mass_pos)) (H.speed_le hd)

lemma Route.budget (H : Route M δ I A) (K : Gram M G) (hd : 0<δ) (i : ι) :
    A.t^2/2-⟪G i,motion δ G A⟫-δ^2*A.gap i=speed M^2/2 := by
  change bill G δ A i=_
  induction H with
  | start => simp [bill,motion,evalVec,launch]
  | step prev sub he L ih =>
    rw [bill_same K ((prev.aligned K.symmetric).shrink sub) L hd i he,ih]

end PL01.Family.Coin.Fixed.Core.Saddle
