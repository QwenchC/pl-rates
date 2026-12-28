import Papers.MomentLimit
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

open ScalePath
variable {p ℓ : ℝ}

def scores (e : ℝ) := Set.range fun T : Sample e => T.O.Xi

theorem cap_sup (he : 0≤e) (he' : e<1) :
    IsLUB (scores e) (C (arccos e)^2) ∧ C (arccos e)^2∉scores e := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨T,rfl⟩
    exact T.strict.le
  · intro r hr
    obtain ⟨ts,hs,ht⟩ := approximants he he'
    exact le_of_tendsto ((c_lim ht).pow 2) (Eventually.of_forall fun n =>
      ((ts n).bottom (hs n)).trans (hr ⟨ts n,rfl⟩))
  rintro ⟨T,hT⟩
  exact T.strict.ne hT

lemma phase (he : 0≤e) (he' : e<1) :
    C (arccos e)^2≤1 ↔ criticalError≤e := by
  obtain ⟨ts,_⟩ := approximants he he'
  have H := (ts 0).arc.H
  have T := solution
  have heq := cos_arccos ((by norm_num : (-1:ℝ)≤0).trans he) he'.le
  have h1 : C (arccos e)^2≤1 ↔ C (arccos e)≤1 := by
    simpa using sq_le_sq₀ H.cpos.le (zero_le_one' ℝ)
  rw [h1,← T.2.1,C_strict.le_iff_le H T.1]
  constructor
  · intro h
    exact (cos_le_cos_of_nonneg_of_le_pi H.pos.le T.1.lt.le h).trans_eq heq
  intro h
  by_contra! hh
  exact (cos_lt_cos_of_nonneg_of_le_pi T.1.pos.le H.lt.le hh).not_ge (h.trans_eq heq.symm)

def Uniform (e : ℝ) (I : Set ℝ) :=
  ∀ {p ℓ h : ℝ},Valid p ℓ → Best p ℓ e h →
    Search.All Plane p ℓ e (factorSq p ℓ h e) I

theorem threshold (he : 0≤e) (he' : e<1) {I : Set ℝ} (hi : Ioi 0⊆I) :
    Uniform e I ↔ criticalError≤e := by
  rw [← phase he he']
  constructor
  · intro ha
    apply (cap_sup he he').1.2
    rintro _ ⟨T,rfl⟩
    exact (Search.criterion T.H T.O T.negative hi).mp (ha T.H.valid T.best)
  intro hc p ℓ h H B
  by_cases hu : 0≤ℓ ∨ ¬Interior p ℓ
  · exact Search.convex H he he' B hu (hi B.1)
  push Not at hu
  obtain ⟨T,rfl,rfl,rfl⟩ := sample_for hu.2 hu.1 he he' B
  exact (Search.criterion T.H T.O T.negative hi).mpr (T.strict.le.trans hc)

end PL01.Family.Relative.Threshold
