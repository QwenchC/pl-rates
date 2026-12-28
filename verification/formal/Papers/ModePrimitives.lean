import Papers.ModeConstant
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

def update (A : Ledger) (u v w : ℝ → ℝ) : Ledger :=
  ⟨A.M,A.G,A.J,A.D,u,v,w⟩

structure Regular (P : Modes) (A : Ledger) (a b : ℝ) : Prop where
  cg : ContinuousOn A.G (Icc a b)
  cj : ContinuousOn A.J (Icc a b)
  ct : ContinuousOn P.t (Icc a b)

theorem Regular.make (H : P.Regular A a b) (hab : a<b) (x y : ℝ) :
    ∃ u v w : ℝ → ℝ, u a=x ∧ v a=0 ∧ w a=y ∧
      ∀ t∈Icc a b, P.Totals (update A u v w) t := by
  obtain ⟨u,hu,h1⟩ := primitive (x:=x) hab H.cg
  obtain ⟨v,hv,h2⟩ := primitive (x:=0) hab H.cj
  obtain ⟨w,hw,h3⟩ := primitive (x:=y) hab (H.ct.mul H.cg)
  exact ⟨u,v,w,hu,hv,hw,fun t ht => ⟨h1 t ht,h2 t ht,h3 t ht⟩⟩

def Cap (P : Modes) (A : Ledger) (a b k : ℝ) :=
  ∀ f : ℝ → ℝ, ∀ x : ℝ, Tendsto f (𝓝[>] a) (𝓝 x) →
    (∀ t∈Ioc a b,HasDerivAt f ((1-P.s t)*A.J t) t) → f b-x≤k

theorem cap (hab : a<b) (hs : ContinuousOn P.s (Icc a b)) (hj : ContinuousOn A.J (Icc a b))
    (h : (∫ t in a..b,(1-P.s t)*A.J t)≤k) : P.Cap A a b k := by
  let g := fun t => (1-P.s t)*A.J t
  have hg : ContinuousOn g (Icc a b) := (continuousOn_const.sub hs).mul hj
  obtain ⟨v,hv,hv'⟩ := primitive (x:=0) hab hg
  intro f x hf hd
  have hj' : Tendsto v (𝓝[>] a) (𝓝 0) := hv ▸
    (hv' a (left_mem_Icc.mpr hab.le)).continuousAt.continuousWithinAt
  have e := same hab (hf.sub hj') (fun t ht => by
    have he := (hd t ht).sub (hv' t (Ioc_subset_Icc_self ht))
    simpa only [g,sub_self] using! he)
  have h1 : (∫ t in a..b,g t)=v b-v a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le hab.le];exact hv'
    exact hg.intervalIntegrable_of_Icc hab.le
  change (∫ t in a..b,g t)≤k at h
  rw [h1,hv] at h
  linarith only [e,h]
end Modes
end PL01.Family.PG.Action
