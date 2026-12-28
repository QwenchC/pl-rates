import Papers.SailWords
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

omit [Fintype ι] [DecidableEq ι] in
lemma Decr.add (h : Decr U xs) (g : Decr V xs) (ht : 0≤ t) :
    Decr (U+t • V) xs := by
  rw [Decr,List.pairwise_iff_getElem]
  intro i j hi hj e
  exact add_le_add (List.pairwise_iff_getElem.mp h i j hi hj e)
    (mul_le_mul_of_nonneg_left (List.pairwise_iff_getElem.mp g i j hi hj e) ht)

omit [Fintype ι] in
lemma ranked (hd : xs.Nodup) (h : ∀ i∈xs,∀ j∈xs,xs.idxOf i<xs.idxOf j → H j≤H i) :
    Decr H xs := by
  rw [Decr,List.pairwise_iff_getElem]
  intro i j hi hj e
  apply h _ (List.getElem_mem hi) _ (List.getElem_mem hj)
  simpa only [hd.idxOf_getElem] using e

lemma directions (hd : xs.Nodup) (V : Vec ι) :
    ∃ U : Vec ι, Decr U xs ∧ Decr (U+V) xs := by
  let U : Vec ι := fun i => -2*‖V‖*(xs.idxOf i : ℝ)
  have h : ∀ i j, xs.idxOf i<xs.idxOf j → 2*‖V‖≤U i-U j := by
    intro i j e
    have h₁ : (xs.idxOf i:ℝ)+1≤xs.idxOf j := by exact_mod_cast e
    have h₂ := mul_le_mul_of_nonneg_left h₁ (norm_nonneg V)
    unfold U
    linarith
  refine ⟨U,ranked hd ?_,ranked hd ?_⟩
  · intro i _ j _ e
    linarith only [h i j e,norm_nonneg V]
  intro i _ j _ e
  rw [Pi.add_apply,Pi.add_apply]
  have he (k) : |V k|≤‖V‖ := norm_le_pi_norm V k
  linarith only [(abs_le.mp (he i)).1,(abs_le.mp (he j)).2,h i j e]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

omit [DecidableEq ι] [NormedSpace ℝ E] in
lemma decr_closed {P : E → Vec ι} (hp : ContinuousAt P x₀) (xs : List ι) :
    ∀ᶠ e in 𝓝 x₀, Decr (P e) xs → Decr (P x₀) xs := by
  have h : ∀ᶠ e in 𝓝 x₀, ∀ i j, P e j≤P e i → P x₀ j≤P x₀ i := by
    simp only [eventually_all]
    intro i j
    rcases le_or_gt (P x₀ j) (P x₀ i) with a|a
    · exact Eventually.of_forall fun _ _ => a
    have hi := continuousAt_pi.mp hp i
    have hj := continuousAt_pi.mp hp j
    exact (hi.eventually_lt hj a).mono fun _ b h => (b.not_ge h).elim
  filter_upwards [h] with e he d
  exact List.Pairwise.imp (fun {i j} h => he i j h) d

end PL01.Family.Coin.Fixed.Core.Saddle
