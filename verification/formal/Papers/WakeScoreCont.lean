import Papers.WakeTax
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

/-- A segment inside a run, possibly a prefix of the full interval. -/
structure Segment (M : Grid ι) (δ : ℝ) (I : Finset ι) (A : Jet ι) (h τ : ℝ) : Prop where
  origin : ∃ J, Route M δ J A ∧ I⊆J
  good : Leg M δ I A h
  len : 0≤h
  last : (fly M δ I A h).t≤τ

namespace Segment
variable (D : Segment M δ I A h τ)
include D

lemma part (hx : x∈Set.Icc (0:ℝ) h) : Route M δ I (fly M δ I A x) :=
  D.origin.choose_spec.1.step D.origin.choose_spec.2 hx.1 (D.good.shorten hx.2)

lemma le_end (hd : 0<δ) (hx : x∈Set.Icc (0:ℝ) h) : (fly M δ I A x).t≤τ :=
  ((D.good.inc hd).monotoneOn hx (Set.right_mem_Icc.mpr D.len) hx.2).trans D.last

lemma force_cont (G : ι → E) (Z : E) (hx : x∈Set.Icc (0:ℝ) h) :
    ContinuousAt (fun t => force G Z (fly M δ I A t)) x := by
  have e := (D.good.scale x hx).ne'
  have ht (i : ι) := (theta_d D.good.axis e i).continuousAt
  unfold force evalVec
  fun_prop

lemma tax_cont (G : ι → E) (T : ℝ) (Z : E) (hx : x∈Set.Icc (0:ℝ) h) :
    ContinuousAt (fun t => tax G δ T τ Z (fly M δ I A t)) x :=
  (continuousAt_const.mul (D.force_cont G Z hx).norm).div_const _

lemma score_cont (K : Trial G N δ T H X τ) (Z : E) (c : ℝ) :
    ContinuousOn (fun t => score G N δ T H τ X Z c (fly M δ I A t)) (Set.Icc 0 h) := by
  have sub (t : ℝ) (ht : t∈Set.Icc (0:ℝ) h) : (fly M δ I A t).t/τ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg ((D.part ht).tp K.scale).le K.time.le,
      (div_le_one K.time).mpr (D.le_end K.scale ht)⟩
  have hm : ContinuousOn (fun t => X ((fly M δ I A t).t/τ)) (Set.Icc 0 h) :=
    ContinuousOn.comp K.lc (fun t _ =>
      ((time_d M δ I A t).continuousAt.div_const _).continuousWithinAt) sub
  have he (t : ℝ) : score G N δ T H τ X Z c (fly M δ I A t)=
      loss G N δ T H τ 0 Z c (fly M δ I A t)+
      ⟪force G Z (fly M δ I A t),X ((fly M δ I A t).t/τ)⟫/δ := by
    have e := variation G N δ T H τ 0 (X ((fly M δ I A t).t/τ)) Z c (fly M δ I A t)
    rw [sub_zero] at e
    unfold score
    linarith only [e]
  simp only [he]
  refine ContinuousOn.add (fun t ht => ?_) ((ContinuousOn.inner ?_ hm).div_const _)
  · exact (K.loss_d D.good.axis (D.good.scale _ ht).ne' (D.part ht) 0 Z c).continuousAt.continuousWithinAt
  exact fun _ ht => (D.force_cont G Z ht).continuousWithinAt
end Segment

end PL01.Family.Coin.Fixed.Core.Saddle
