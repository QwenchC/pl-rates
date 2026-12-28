import Papers.WakeGram
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}

lemma rising {g : ℝ → ℝ} (hd : ∀ t∈Icc a b, ∃ r, HasDerivAt g r t ∧ 0≤r) :
    MonotoneOn g (Icc a b) := by
  have h (t) (ht : t∈Icc a b) := (hd t ht).choose_spec.1
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
  · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  obtain ⟨_,hr,hg⟩ := hd t (interior_subset ht)
  rwa [hr.deriv]

lemma still {g : ℝ → ℝ} (hb : a≤b) (hd : ∀ t∈Icc a b, HasDerivAt g 0 t) :
    g b=g a := by
  have h₁ := rising (a:=a) (b:=b) (g:=g) fun t ht => ⟨_,hd t ht,le_rfl⟩
  have h₂ := rising (a:=a) (b:=b) (g:=fun t => -g t) fun t ht =>
    ⟨_,(hd t ht).neg,by norm_num⟩
  exact le_antisymm (neg_le_neg_iff.mp (h₂ (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb))
    (h₁ (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb)

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : ι → E} {Z : E} {P : ℝ → E}

namespace Leg
variable (L : Leg M δ I A h) (hd : 0<δ)
include L hd

lemma inc : StrictMonoOn (fun x => (fly M δ I A x).t) (Set.Icc 0 h) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (time_d M δ I A t).continuousAt.continuousWithinAt)
  intro x hx
  rw [(time_d M δ I A x).deriv]
  exact mul_pos hd (L.scale _ (interior_subset hx))

lemma forward (hx : x∈Set.Icc 0 h) : A.t≤(fly M δ I A x).t := by
  have h₀ : (0:ℝ)∈Set.Icc 0 h := ⟨le_rfl,hx.1.trans hx.2⟩
  simpa using L.inc hd |>.monotoneOn h₀ hx hx.1

omit L hd in
lemma cover (hh : 0≤h) (ht : t∈Set.Icc A.t (fly M δ I A h).t) :
    ∃ x∈Set.Icc (0:ℝ) h, (fly M δ I A x).t=t := by
  exact intermediate_value_Icc (f:=fun x => (fly M δ I A x).t) hh
    (fun s _ => (time_d M δ I A s).continuousAt.continuousWithinAt)
    (by simpa only [fly_zero] using ht)

end Leg

end PL01.Family.Coin.Fixed.Core.Saddle
