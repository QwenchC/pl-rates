import Papers.HawthornTrail
import Papers.TrailArcRun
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

def walls (D M : Mat N) (G : Ix N → E) : Set (E × ℝ) :=
  {p | ∃ i ≤ N,p=(spread G i,-debitAt i D M+⟪spread G i,tipAt D G i⟫)}

omit [FiniteDimensional ℝ E] in
lemma on_wall (hi : i ≤ N) (D M : Mat N) (G : Ix N → E) :
    (spread G i,-debitAt i D M+⟪spread G i,tipAt D G i⟫) ∈ walls D M G :=
  ⟨i,hi,rfl⟩

omit [FiniteDimensional ℝ E] in
lemma region (hg : Gram M G) (hi : i ≤ N) (hj : j ≤ N) (D : Mat N) :
    Core.residual (lift D) (lift M) i j=
      -debitAt i D M-(-debitAt j D M+⟪spread G j,tipAt D G j⟫-⟪spread G j,tipAt D G i⟫) := by
  rw [tip_value (full_model hg N) hj hj,tip_value (full_model hg N) hi hj,
    Core.residual,debitAt,debitAt]
  ring

omit [FiniteDimensional ℝ E] in
lemma Available.fits (v : Available s) (hi : i < N) (hg : Gram s.bigger G) :
    Trails.fits (s.delta^2) 0 {(0:E)} (walls s.table s.bigger G)
      (tipAt s.table G i) (-debitAt i s.table s.bigger) := by
  obtain ⟨hp,X,hX⟩ := v.row hi hg
  let T := tipAt s.table G i
  let χ := fun u => T+(s.delta^2)⁻¹ • X u
  have hd := v.verified.hd
  have he : height s.delta s.table s.bigger i=Trails.level (s.delta^2) (-debitAt i s.table s.bigger) := by
    rw [height,Trails.level,mul_neg,sub_eq_add_neg]
  refine ⟨χ,⟨he ▸ hp,?_,?_,?_,?_⟩,by simp [χ,T,hX.stop]⟩
  · intro u hu t ht
    have hw := pow_le_pow_left₀ (norm_nonneg _) (hX.lip _ hu _ ht) 2
    rw [mul_pow,Real.sq_sqrt (by positivity),sq_abs,mul_comm,he] at hw
    simp only [χ,add_sub_add_left_eq_sub,←smul_sub,smul_inv_smul₀ (pow_ne_zero 2 hd.ne')]
    exact hw
  · simp
  · simp
  rintro u hu _ _ ⟨j,hj,hb⟩
  have h := hX.paid _ hu (⟨j,by omega⟩ : Ix N)
  rw [Real.sq_sqrt (by positivity),←spread_eq G (⟨j,by omega⟩ : Ix N)] at h
  change _ ≤ s.delta^2*Core.residual (lift s.table) (lift s.bigger) i j+
    ⟪spread G j,X u⟫ at h
  rw [region hg hi.le hj] at h
  cases hb
  rw [←he]
  simp only [χ,T,inner_add_right,real_inner_smul_right]
  rw [height] at h ⊢
  have hz := mul_inv_cancel₀ (pow_ne_zero 2 hd.ne')
  linarith only [h,congrArg (fun t => t*⟪spread G j,X u⟫) hz]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
