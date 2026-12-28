import Papers.ReedLine
import Papers.ReedBoxNS
import Papers.ReedBoxPS
import Papers.ReedBoxNH
import Papers.ReedBoxPH
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

lemma roof_pos (hq : 0≤q) : ∀ x : ℝ, 0<roof q x 4 := by
  intro x
  unfold roof
  positivity

lemma roof_deriv (q x : ℝ) : HasDerivAt (fun s => roof q s 4) (slope q x 4) x := by
  have A := hasDerivAt_id' x
  convert! (((((A.const_add 1).pow 2).const_mul (4*q)).const_add 1).const_mul 2048) using 1
  unfold slope
  ring

lemma big_pos (_ : ℝ) : (0:ℝ)<32768 := by norm_num
lemma big_deriv (x : ℝ) : HasDerivAt (fun _ : ℝ => (32768:ℝ)) 0 x := hasDerivAt_const x _

lemma cub_deriv (v w y z x : ℝ) :
    HasDerivAt (cub v w y z) (grad w y z x) x := by
  have A := hasDerivAt_id' x
  convert! (((A.const_mul w).const_add v).add ((A.pow 2).const_mul y)).add
    ((A.pow 3).const_mul z) using 1
  unfold grad
  ring

def Curves (q ℓ p : ℝ) : Prop :=
  ∃ f X : ℝ → ℝ, (∀ x, 0<f x) ∧ (∀ x, HasDerivAt f (X x) x) ∧
    ∃ v w y z : ℝ, ∀ x∈Icc (0:ℝ) 1,
      Bend q ℓ p x (f x) (X x) (cub v w y z x) (grad w y z x) (f 0) (cub v w y z 0)

theorem curves (hl : -1≤ℓ) (hu : ℓ≤3/4) (hq : 0≤q) (he : q≤Tile.quota ℓ (max ℓ 0)) :
    Curves q ℓ (max ℓ 0) := by
  obtain ⟨s,hs,es⟩ := unit_range hq he
  rw [←es] at hq ⊢
  rcases le_total s (2/5) with a|a
  · obtain ⟨r,hr,er⟩ := unit_range hs.1 a
    rw [←er] at hq ⊢
    rcases le_total ℓ 0 with h|h
    · have hy : ℓ+1∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      rw [max_eq_right h] at hq ⊢
      refine ⟨_,_,roof_pos hq,roof_deriv _,(cNS0 r (ℓ+1)),(cNS1 r (ℓ+1)),(cNS2 r (ℓ+1)),0,?_⟩
      intro x hx
      simpa only [add_sub_cancel_right] using boxNS hr hy hx
    obtain ⟨y,hy,ey⟩ := unit_range h hu
    rw [max_eq_left h,←ey] at hq ⊢
    exact ⟨_,_,roof_pos hq,roof_deriv _,(cPS0 r y),(cPS1 r y),(cPS2 r y),0,fun _ hx => boxPS hr hy hx⟩
  · obtain ⟨r,hr,er⟩ := Tile.affinely a hs.2
    rw [show (1:ℝ)-2/5=3/5 by norm_num] at er
    rw [←er] at hq ⊢
    rcases le_total ℓ 0 with h|h
    · have hy : ℓ+1∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      rw [max_eq_right h] at hq ⊢
      refine ⟨_,_,big_pos,big_deriv,(cNH0 r (ℓ+1)),(cNH1 r (ℓ+1)),(cNH2 r (ℓ+1)),(cNH3 r (ℓ+1)),?_⟩
      intro x hx
      simpa only [add_sub_cancel_right] using boxNH hr hy hx
    obtain ⟨y,hy,ey⟩ := unit_range h hu
    rw [max_eq_left h,←ey] at hq ⊢
    exact ⟨_,_,big_pos,big_deriv,(cPH0 r y),(cPH1 r y),(cPH2 r y),(cPH3 r y),fun _ hx => boxPH hr hy hx⟩

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
