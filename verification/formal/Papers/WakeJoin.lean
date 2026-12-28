import Papers.WakeWalk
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

lemma next_band (H : Route M δ I A) (K : Gram M G) (hd : 0<δ)
    (sub : J⊆I) (hh : 0≤h) (L : Leg M δ J A h) :
    ∃ P, Band M G P A.t (fly M δ J A h).t ∧
      P A.t=motion δ G A ∧ P (fly M δ J A h).t=motion δ G (fly M δ J A h) := by
  choose! k hk he using fun t (ht : t∈Set.Icc A.t (fly M δ J A h).t) => Leg.cover hh ht
  let T := fun t : ℝ => (fly M δ J A t).t
  have ht : ∀ x∈Set.Icc (0:ℝ) h,T x∈Set.Icc A.t (T h) := fun x hx =>
    ⟨L.forward hd hx,(L.inc hd).monotoneOn hx (Set.right_mem_Icc.mpr hh) hx.2⟩
  have eq (x : ℝ) (hx : x∈Set.Icc (0:ℝ) h) : k (T x)=x :=
    (L.inc hd).injOn (hk _ (ht _ hx)) hx (he _ (ht _ hx))
  refine ⟨fun t => motion δ G (fly M δ J A (k t)),⟨?_,?_⟩,?_,?_⟩
  · intro a ha b hb hab
    have h₁ : k a≤k b := by
      by_contra! h
      have q := (L.inc hd) (hk _ hb) (hk _ ha) h
      simp only [he a ha,he b hb] at q
      exact q.not_ge hab
    have e := travel K ((H.aligned K.symmetric).shrink sub) L hd (hk _ ha) (hk _ hb) h₁
    rw [he a ha,he b hb] at e
    exact e
  · intro a ha i
    have r := H.step sub (hk _ ha).1 (L.shorten (hk _ ha).2)
    have e := r.budget K hd i
    rw [he a ha] at e
    linarith only [e,mul_nonneg (sq_nonneg δ) (r.gap_nn K.symmetric hd i)]
  · have e := eq 0 (Set.left_mem_Icc.mpr hh)
    simp only [T,fly_zero] at e
    simp only [e,fly_zero]
  have e := eq h (Set.right_mem_Icc.mpr hh)
  simp only [T] at e
  simp only [e]

lemma Route.band (H : Route M δ I A) (K : Gram M G) (hd : 0<δ) :
    ∃ P, Band M G P 0 A.t ∧ P A.t=motion δ G A := by
  induction H with
  | start hr hm => exact first_band hr hm K
  | @step I J A h prev sub len L ih =>
    obtain ⟨P,hP,e⟩ := ih
    obtain ⟨Q,hQ,ea,eb⟩ := next_band prev K hd sub len L
    refine ⟨_,hP.attach hQ (e.trans ea.symm),?_⟩
    have ht := L.forward hd (Set.right_mem_Icc.mpr len)
    split
    next he =>
      have h := ht.antisymm he
      exact ((congrArg P h.symm).trans e).trans
        (ea.symm.trans ((congrArg Q h).trans eb))
    exact eb

end PL01.Family.Coin.Fixed.Core.Saddle
