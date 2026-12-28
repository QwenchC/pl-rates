import Papers.ActionSquare
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

structure Chart (p ℓ a b : ℝ) (F : ℝ → State) (W L U : ℝ → ℝ) (C : ℝ) : Prop where
  lc : 0≤C
  cl : ContinuousOn L (Icc a b)
  cu : ContinuousOn U (Icc a b)
  kw : ∀ t∈Icc a b, HasDerivAt W (-(p*L t+U t)*W t) t
  pos : ∀ t∈Icc a b, 0<(F t).r ∧ 0≤U t
  rule : ∀ t∈Icc a b, ∃ V R,Moves F t V ∧ Rule ℓ (W t) (L t) (U t) (F t) V R ∧
    L t≤C*(F t).r ∧ V.r≤(U t+ℓ*L t)*(F t).r+C*(F t).r

namespace Model
variable (B : Model E p ℓ β)
variable {P : E} {df c0 : ℝ} {V : State} {F : ℝ → State} {W L U : ℝ → ℝ}

lemma value_cont (h : Moves F t V) (z : E) :
    ContinuousAt (fun u : ℝ × E => B.value (F u.1) P df c0 u.2) (t,z) := by
  have ca := h.dA.continuousAt
  have ch := h.dH.continuousAt
  have cn := h.dN.continuousAt
  have cd := h.dd.continuousAt
  have ce := (B.extra_der (P:=P) (df:=df) (c0:=c0) h).continuousAt
  have hp := psi_cont B.sec
  have fst : ContinuousAt (fun u : ℝ × E => u.1) (t,z) := continuous_fst.continuousAt
  have snd : ContinuousAt (fun u : ℝ × E => u.2) (t,z) := continuous_snd.continuousAt
  exact (((((ca.comp fst).mul ((snd.norm.pow 2).div_const 2)).sub
    ((ch.comp fst).mul (continuousAt_const.inner snd))).sub
    ((cn.comp fst).mul (continuousAt_const.inner snd))).sub
    ((cd.comp fst).mul (hp.continuousAt.comp snd))).add (ce.comp fst)

lemma chart (T : Chart p ℓ a b F W L U C) (A : B.SplitEdge P df) (c0 : ℝ) :
    B.Sweep a b (fun t => (F t).r) W L U (fun t => B.value (F t) P df c0) C := by
  refine ⟨?_,fun _ h => (T.kw _ h).continuousAt.continuousWithinAt,
    T.cl,T.cu,?_,T.lc,fun _ h => (T.pos _ h).1,?_,?_,?_⟩
  · intro t h
    obtain ⟨V,_,hv,_⟩ := T.rule t h
    exact hv.dr.continuousAt.continuousWithinAt
  · rintro ⟨t,z⟩ ht
    obtain ⟨V,_,hv,_⟩ := T.rule t ht.1
    exact (B.value_cont hv z).continuousWithinAt
  · intro t h
    obtain ⟨_,_,_,r,_⟩ := T.rule t h
    exact r.kp
  · intro t h
    obtain ⟨_,_,_,r,_⟩ := T.rule t h
    exact r.lk
  intro t ht
  have h := Ioc_subset_Icc_self ht
  obtain ⟨V,R,hv,r,h1,h2⟩ := T.rule t h
  exact ⟨(T.pos _ h).2,h1,⟨V.r,hv.dr,h2⟩,T.kw _ h,B.local_hamilton r A hv c0⟩
end Model
end PL01.Family.PG.Action
