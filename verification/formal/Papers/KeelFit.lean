import Papers.KeelPath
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

open Trails

lemma ht_eq (R : Schedule N) (i : ℕ) : R.ht i=Trails.level (R.δ^2) (-R.cost i) := by
  simp [Schedule.ht,Schedule.cost,Trails.level,heightAt,sub_eq_add_neg]

theorem fits (hz : R.safe Z) (hi : i<N) (K : Models (R.mat Z) G N) :
    Trails.fits (R.δ^2) 0 (↑((entered G N)ᗮ) : Set E) (covers R Z G N)
      (tipAt (R.plan Z) G i) (-R.cost i) := by
  obtain ⟨X,hX⟩ := trail hz hi K
  let T := tipAt (R.plan Z) G i
  have hp := (R.room hi.le).1
  have he : √(2*R.ht i)^2=2*R.ht i := Real.sq_sqrt (by positivity)
  refine ⟨projected (entered G N) R.δ T X,⟨ht_eq R i ▸ hp,?_,?_,?_,?_⟩,?_⟩
  · intro t ht u hu
    have h := (project_speed R.hd (entered G N) T X t u).trans (hX.lip _ ht _ hu)
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow,he,sq_abs,mul_comm,ht_eq] at h₁
    exact h₁
  · intro u _
    simp
  · intro u _ v hv
    apply ((entered G N).mem_orthogonal' _).mp hv
    exact add_mem (tip_mem _ _ hi.le) (Submodule.smul_mem _ _ (straightened _ _))
  · rintro u hu _ _ ⟨j,hj,e⟩
    have h := hX.paid _ hu ⟨j,by omega⟩
    have hc := region_eq K le_rfl hi.le hj
    have hg : gap i (R.plan Z) (R.mat Z) ⟨j,by omega⟩=
        -R.cost i-(plane R Z G j-⟪spread G j,T⟫) := hc.symm
    have hv : G ⟨j,by omega⟩=spread G j := (spread_eq G ⟨j,by omega⟩).symm
    rw [hg,hv,he] at h
    cases e
    rw [←ht_eq]
    have h₁ := project_eq R.hd (entered G N) T X (old G hj) u
    have h₂ : R.ht i=1-R.δ^2*R.cost i := rfl
    rw [h₂] at h ⊢
    linarith only [h,h₁]
  simp [projected,hX.stop,T]

end PL01.Family.Coin.Fixed.Core.Star.Play
