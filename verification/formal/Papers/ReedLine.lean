import Papers.ReedBoxS0
import Papers.ReedBoxS1
import Papers.ReedBoxS2
import Papers.ReedBoxS3
import Papers.ReedVertical
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

lemma unit_range (h₁ : 0≤q) (h₂ : q≤u) : ∃ r∈Icc (0:ℝ) 1, u*r=q := by
  obtain ⟨r,hr,he⟩ := Tile.affinely h₁ h₂
  exact ⟨r,hr,by simpa only [zero_add,sub_zero] using he⟩

lemma lines (hl : -1≤ℓ) (hu : ℓ≤3/4) (hq : 0≤q) (he : q≤Tile.quota ℓ (max ℓ 0)) :
    ∃ h : ℝ, 0<h ∧ ∀ x∈Icc (0:ℝ) 1, Line q ℓ (max ℓ 0) x h := by
  obtain ⟨r,hr,er⟩ := unit_range hq he
  rw [←er]
  rcases le_total ℓ 0 with h|h
  · have hy : ℓ+1∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    rw [max_eq_right h]
    exact ⟨3/2,by norm_num,fun _ hx => by simpa only [add_sub_cancel_right] using boxS0 hr hy hx⟩
  rw [max_eq_left h]
  rcases le_total ℓ (1/16) with ha|ha
  · obtain ⟨y,hy,ey⟩ := unit_range h ha
    rw [←ey]
    exact ⟨3/2,by norm_num,fun _ hx => boxS1 hr hy hx⟩
  rcases le_total ℓ (1/4) with hb|hb
  · obtain ⟨y,hy,ey⟩ := Tile.affinely ha hb
    rw [show (1:ℝ)/4-1/16=3/16 by norm_num] at ey
    rw [←ey]
    exact ⟨1,one_pos,fun _ hx => boxS2 hr hy hx⟩
  obtain ⟨y,hy,ey⟩ := Tile.affinely hb hu
  rw [show (3:ℝ)/4-1/4=1/2 by norm_num] at ey
  rw [←ey]
  exact ⟨1/2,by norm_num,fun _ hx => boxS3 hr hy hx⟩

lemma flat_pos (h₁ : 0≤q) (h₂ : q<1) (hh : 0≤h) (hx : x∈Icc (0:ℝ) 1) :
    0<flat q x h := by
  have he := mul_le_of_le_one_right h₁ hx.2
  have hk := mul_le_of_le_one_right h₁ (show x^2≤1 by nlinarith only [hx.1,hx.2])
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr (he.trans_lt h₂))
    (mul_nonneg (mul_nonneg hh h₁) (sub_nonneg.mpr (hk.trans h₂.le)))

lemma flat_deriv (q h x : ℝ) : HasDerivAt (fun s => flat q s h) (df q x h) x := by
  have A := hasDerivAt_id' x
  convert! ((A.const_mul q).const_sub 1).add (((A.pow 2).const_mul q).const_sub 1 |>.const_mul (h*q)) using 1
  unfold df
  ring

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
