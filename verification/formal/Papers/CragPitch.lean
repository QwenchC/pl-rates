import Papers.CragMesh
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c h d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}
variable {S : Spec} {T : Set Tick} {L R X Y Z : Tick}

namespace Origin
variable (O : Origin S)

lemma size (S : Spec) (hi : 0< i) (j : ℚ) :
    ∃ n : ℕ,0< n ∧ ((j:ℝ)-i)/n ≤ i ∧
      S.strength*Mean.level S.data.fee S.star/i*(((j:ℝ)-i)/n)≤S.tol := by
  have h : (0:ℝ)< i := by exact_mod_cast hi
  have hv := S.tp
  let x := (j:ℝ)-i
  let c := S.strength*Mean.level S.data.fee S.star/i
  obtain ⟨n,hn,h₁⟩ := Chain.count (max (x/i) (c*x/S.tol)) zero_lt_one
  rw [mul_one,max_le_iff] at h₁
  have hp : (0:ℝ)< n := by exact_mod_cast hn
  exact ⟨n,hn,(div_le_iff₀' hp).mpr ((div_le_iff₀ h).mp h₁.1),
    (mul_div_assoc c x (n:ℝ)).symm.trans_le ((div_le_iff₀' hp).mpr ((div_le_iff₀ hv).mp h₁.2))⟩

lemma cover (hi : 0< i) (hj : i<j) (hj' : j<1)
    (hb : S.goal≤O.d-2*O.d*i) (hn : 0< n) (hδ : ((j:ℝ)-i)/n≤ i)
    (hμ : S.strength*Mean.level S.data.fee S.star/i*(((j:ℝ)-i)/n)≤S.tol)
    (ht : t∈Ico (0:ℝ) (O.knot i j).time) :
    let P := O.knot i '' (grid i j n '' Iic n)
    ∃ X∈P,∃ Y∈P,X.time≤ t ∧ t<Y.time ∧
      κ*(S.goal-t)≤Y.slope ∧ S.k Y-S.k X≤S.tol := by
  intro P
  let f := fun m => (O.knot i (grid i j n m)).time
  have h₀ : f 0=0 := by simp [f,grid_zero,O.position]
  have h₁ : f n=(O.knot i j).time := by unfold f;rw [grid_end _ _ hn]
  obtain ⟨m,hm,hx,hy⟩ := places f (h₀.trans_le ht.1) (ht.2.trans_eq h₁.symm)
  let u := grid i j n m
  let v := grid i j n (m+1)
  have hu : u∈Icc i j := grid_range hj.le hn hm.le
  have hv : v∈Icc i j := grid_range hj.le hn hm
  have hiu : u∈Ioo (0:ℚ) 1 := ⟨hi.trans_le hu.1,hu.2.trans_lt hj'⟩
  have hiv : v∈Ioo (0:ℚ) 1 := ⟨hi.trans_le hv.1,hv.2.trans_lt hj'⟩
  have hstep : (v:ℝ)-u=((j:ℝ)-i)/n := grid_step i j n m
  refine ⟨O.knot i u,mem_image_of_mem _ (mem_image_of_mem _ hm.le),
    O.knot i v,mem_image_of_mem _ (mem_image_of_mem _ (show m+1≤ n from hm)),hx,hy,?_,?_⟩
  · apply le_trans _ (O.stiffness i hiv)
    apply mul_le_mul_of_nonneg_left _ kp.le
    change (O.knot i u).time≤ t at hx
    rw [O.position] at hx
    linarith only [hx,hb,mul_le_mul_of_nonneg_left (hstep.trans_le hδ) O.dp.le]
  have h₂ := O.lines i hiu hiv
  have h₃ := O.slope_cap hi hu.1 hiu.2
  have he : 0≤((j:ℝ)-i)/n := div_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hj.le)) (Nat.cast_nonneg _)
  rw [Spec.line,O.position,O.position,←mul_sub,sub_sub_sub_cancel_right,hstep,←mul_assoc] at h₂
  linarith only [h₂,(mul_le_mul_of_nonneg_right h₃ he).trans hμ,
    S.diff_nn (Mean.radius (O.knot i u).pt) (Mean.radius (O.knot i v).pt)]
end Origin

end PL01.Family.Coin.Noise.OracleGame.Ladder
