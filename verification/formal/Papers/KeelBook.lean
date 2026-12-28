import Papers.KeelChoose
open Real Set Filter Metric Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Play
open Saddle Steps
variable {N n k i j l : ℕ} {δ η r a b c s t : ℝ} {B : Slot N}
variable {p q : Ix N} {M D Z Z' : Mat N}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {G H : Ix N → E} {P V W : Submodule ℝ E} {x e y u v : E}
variable {R : Schedule N}

open Oracle Oracle.Ill.Batch
variable {C D₁ : Steps.Sheet E R.δ} {M₀ : Alg E}

variable {U : Row N}

def amend (R : Schedule N) (Z : Mat N) (p : Ix N) (U : Row N) : Mat N := fun i =>
  if i<p then Z i else if i=p then U else silent R.B R.η i

lemma amend_at (R : Schedule N) (Z : Mat N) (p : Ix N) (U : Row N) :
    amend R Z p U p=U := by simp [amend]

lemma amend_same (hp : p.val=n+1) (R : Schedule N) (Z : Mat N) (U : Row N) :
    Same Z (amend R Z p U) n := by
  intro j hj
  have h : j<p := show j.val<p.val by omega
  exact ite_eq_left h

lemma silent_last (R : Schedule N) : silent R.B R.η (Fin.last N)=0 := by
  funext q
  rw [silent,Pi.zero_apply]
  split
  next h => rw [R.good.last q h];ring
  rfl

lemma amend_safe (hz : R.safe Z) (hp : p.val<N) (hu : allowed p U) (he : ‖U‖≤R.rad) :
    R.safe (amend R Z p U) := by
  constructor
  · intro i j hi
    unfold amend at hi
    split at hi
    next h => exact hz.1 i j hi
    next h =>
      split at hi
      next e =>
        subst i
        exact ⟨Classical.byContradiction fun e => hi (hu j e),hp⟩
      next h' =>
        have h₁ : j< i := Classical.byContradiction fun e => hi (silent_allowed _ _ _ _ e)
        refine ⟨h₁,?_⟩
        by_contra! hn
        have hy : i=Fin.last N := Fin.ext (by simp;omega)
        subst i
        rw [silent_last] at hi
        exact hi rfl
  apply (pi_norm_le_iff_of_nonneg R.hp.le).mpr
  intro i
  unfold amend
  split
  · exact (norm_le_pi_norm Z i).trans hz.2
  split
  · exact he
  exact R.good.quiet _

lemma amend_boundary (hz : R.safe Z) (hp : p.val<N) (hu : allowed p U) (he : ‖U‖=R.rad) :
    ‖amend R Z p U‖=R.rad := by
  have h := norm_le_pi_norm (amend R Z p U) p
  rw [amend_at,he] at h
  exact (amend_safe hz hp hu he.le).2.antisymm h

lemma quiet (R : Schedule N) (Z : Mat N) (p : Ix N) (U : Row N)
    {i j : Ix N} (hi : p< i) (hj : j< i) :
    R.mat (amend R Z p U) i j=0 := by
  apply silent_vanish (by have := R.hn;omega) R.unit _ hj
  rw [amend,ite_eq_right (not_lt.mpr hi.le),ite_eq_right hi.ne']

lemma trim (R : Schedule N) (hp : allowed p U) (h : R.rad<‖U‖) :
    ∃ V : Row N, V∈face p R.rad ∧ ∃ a : ℝ, 1≤a ∧ U=a • V := by
  have hu := R.hp.trans h
  refine ⟨(R.rad/‖U‖) • U,⟨?_,?_⟩,‖U‖/R.rad,(one_le_div R.hp).mpr h.le,?_⟩
  · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos R.hp hu),div_mul_cancel₀ _ hu.ne']
  · intro j hj
    simp [hp j hj]
  rw [smul_smul,div_mul_div_cancel₀ R.hp.ne',div_self hu.ne',one_smul]

end PL01.Family.Coin.Fixed.Core.Star.Play
