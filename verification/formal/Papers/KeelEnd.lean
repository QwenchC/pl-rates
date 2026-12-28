import Papers.KeelFit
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

omit [FiniteDimensional ℝ E] in section

lemma last_orth (hz : R.safe Z) (K : Models (R.mat Z) G N)
    (hn : n+1=N) : spread G N∈(entered G n)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro x hx
  obtain ⟨f,rfl⟩ := expanded hx
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [real_inner_smul_right,← K _ le_rfl _ (by have := Finset.mem_range.mp hj;omega)]
  have h : j<N := by have := Finset.mem_range.mp hj;omega
  rw [lift_coe _ le_rfl h.le]
  exact mul_eq_zero.mpr (Or.inr (R.last hz ⟨j,by omega⟩ (show j<N from h)))

lemma last_sq (hz : R.safe Z) (K : Models (R.mat Z) G N) :
    ⟪spread G N,spread G N⟫=R.step (Fin.last N) := by
  rw [← K N le_rfl N le_rfl,R.final_cost hz]
  exact lift_val _ (Fin.last N) (Fin.last N)

lemma last_total (R : Schedule N) :
    R.cost N=earn R.B+R.step (Fin.last N)/2 := by
  have hn : 0<N := by have := R.hn;omega
  rw [←R.good.goal,meanLoss,score_eq hn]
  have he : lift (matrix R.B) N N=matrix R.B (Fin.last N) (Fin.last N) :=
    lift_val _ (Fin.last N) (Fin.last N)
  have hi := R.final_cost R.blank
  have hm : R.mat 0=matrix R.B := by
    have e := build_scale R.B R.η 0 0
    rw [zero_smul,answer_zero] at e;exact e
  rw [hm] at hi
  rw [he,hi,sub_add_cancel]
  rfl

lemma end_wall (hz : R.safe Z) (K : Models (R.mat Z) G N) (hn : n+1=N) :
    (spread G N,-earn R.B+⟪spread G N,spread G N⟫/2)∈covers R Z G N := by
  have he : place (absolute (lift (R.plan Z))) (spread G) N ∈ entered G n := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (old G (by have := Finset.mem_range.mp hj;omega))
  have h₁ := ((entered G n).mem_orthogonal' _).mp (last_orth hz K hn) _ he
  refine ⟨N,le_rfl,?_⟩
  rw [plane,tipAt,inner_add_right,h₁,last_sq hz K,last_total]
  congr 1
  ring
end

end PL01.Family.Coin.Fixed.Core.Star.Play
