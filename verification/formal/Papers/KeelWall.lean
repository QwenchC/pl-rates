import Papers.KeelRows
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

lemma obtain_price (hz : R.safe Z) (hi : i<N) :
    ∃ A : Jet (Ix N),Priced (R.mat Z) R.δ (gap i (R.plan Z) (R.mat Z)) A ∧ R.ht i≤A.t^2/2 :=
  (R.law hz).price i hi

lemma no_gap (hz : R.safe Z) (hi : i<N) (hj : j≤N) :
    0≤residual (lift (R.plan Z)) (lift (R.mat Z)) i j := by
  obtain ⟨A,hA,_⟩ := obtain_price hz hi
  have h := hA.arc.choose_spec.gap_nn hA.shape hA.pos ⟨j,by omega⟩
  rw [hA.cost] at h
  exact h

omit [FiniteDimensional ℝ E] in section
lemma feasible (hz : R.safe Z) (h : Models (R.mat Z) G n) (hn : n<N) (hi : i≤ n) :
    (R.δ • tipAt (R.plan Z) G i,R.ht i)∈region R.δ (entered G n) (covers R Z G n) := by
  refine ⟨Submodule.smul_mem _ _ (tip_mem _ _ hi),R.room (hi.trans hn.le),?_⟩
  rintro _ ⟨j,hj,rfl⟩
  have he := region_eq h hn.le hi hj
  have hl := no_gap hz (hi.trans_lt hn) (hj.trans hn.le)
  rw [←he] at hl
  simp only [Wall,real_inner_smul_right,Schedule.ht,heightAt]
  unfold Schedule.cost at hl
  linarith only [mul_nonneg (sq_nonneg R.δ) hl]

lemma on_plane (R : Schedule N) (Z : Mat N) (G : Ix N → E) (i : ℕ) :
    R.ht i=1+R.δ^2*plane R Z G i-R.δ^2*⟪spread G i,tipAt (R.plan Z) G i⟫ := by
  unfold plane Schedule.ht heightAt Schedule.cost
  ring

lemma side_eq (h : Models (R.mat Z) G n) (_hn : n≤N) (h₁ : 0=i) :
    R.ht i+‖R.δ • tipAt (R.plan Z) G i‖^2/2=1 := by
  subst i
  rw [tip_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←real_inner_self_eq_norm_sq,
      ←h _ (Nat.zero_le _) _ (Nat.zero_le _)]
  have e : lift (R.mat Z) 0 0=matrix R.B 0 0 := (lift_val (R.mat Z) 0 0).trans (R.start_entry _)
  rw [e,Schedule.ht,heightAt,bill_zero]
  ring
end

end PL01.Family.Coin.Fixed.Core.Star.Play
