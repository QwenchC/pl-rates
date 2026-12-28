import Papers.HawthornFits
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Star.Play Finset
variable {N i j k l : ℕ} {δ x y : ℝ} {p q : Ix N} {D M : Mat N}
  {U : Block (N+1)} {s : Source (N+1)}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Ix N → E} {F : Smooth E}

open Trails
def input (D : Mat N) (G : Ix N → E) (i : ℕ) :=
  place (absolute (lift D)) (spread G) i

lemma plays (h : ∀ i < N, F.g (δ • input D G i)= -(δ • spread G i)) (hi : i ≤ N) :
    Fixed.site F (absolute (lift D)) i=δ • input D G i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [Fixed.played]
    unfold input place
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hl := Finset.mem_range.mp hj
    rw [Fixed.gradients,negGrad,ih j hl (by omega),h j (by omega),neg_neg,smul_comm]

lemma terminal (hg : Gram M G)
    (hs : Trails.Solution (Trails.cone δ 0 {(0:E)} (walls D M G)) F) :
    prize δ D M ≤ F.f (δ • input D G N) := by
  let U := spread G N
  let b := -debitAt N D M+⟪U,tipAt D G N⟫
  have hm : (U,b) ∈ walls D M G := on_wall le_rfl D M G
  have ht : ∀ w ∈ Trails.cone δ 0 {(0:E)} (walls D M G),
      1+δ^2*b-⟪δ • U,w.1⟫ ≤ w.2 := by
    rintro _ ⟨e,χ,t,hχ,hy,rfl⟩
    rw [real_inner_smul_left,real_inner_smul_right]
    linarith only [hχ.cut t hy _ _ hm]
  have h := hs.guard _ _ ht (δ • input D G N)
  have hv : U=G (Fin.last N) := spread_eq G (Fin.last N)
  have he : ‖U‖^2=M (Fin.last N) (Fin.last N) := by
    rw [hv,←real_inner_self_eq_norm_sq,hg]
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he,
    real_inner_smul_left,real_inner_smul_right] at h
  rw [prize,height]
  have ha : ⟪U,U⟫=M (Fin.last N) (Fin.last N) := by rw [real_inner_self_eq_norm_sq,he]
  change 1+δ^2*(-debitAt N D M+⟪U,input D G N+U⟫)-_ -_ ≤ _ at h
  rw [inner_add_right,ha] at h
  linarith only [h]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
