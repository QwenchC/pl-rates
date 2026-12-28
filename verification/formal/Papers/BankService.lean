import Papers.BankSide
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave

lemma large_move (D : B.Radial) (hl : 3/4≤ℓ) (hq : 5/8≤B.z^2) :
    7/3*B.F (-B.z)≤B.z*B.S B.z ∧ 5/2*B.F (-B.z)≤B.F B.z := by
  have hh : 0≤ℓ := by linarith only [hl]
  have hz := B.run.hz
  have h₀ : B.F (-B.z)≤Mirror.origin B := by
    unfold Mirror.origin P
    linarith only [mul_nonneg (mul_nonneg hh hz.le) D.pos.le]
  have h₁ := B.run.lower (B.fp.trans_le h₀).le
  have hn := npos B.run.lt B.run.right
  have hf := B.fp
  have hl' : 7/3*n ℓ B.z≤2*B.z^2 := by
    rw [n]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg B.z),hq]
  have h : 7/3*B.F (-B.z)≤B.z*B.S B.z := by
    apply le_of_mul_le_mul_left _ hn
    change 2*B.z*Mirror.origin B≤_ at h₁
    linarith only [mul_le_mul_of_nonneg_right hl' hf.le,
      mul_le_mul_of_nonneg_left h₀ (sq_nonneg B.z),mul_le_mul_of_nonneg_left h₁ hz.le,
      mul_pos (mul_pos hn hz) D.pos]
  have he := h₀.trans (B.run.end_P B.last_mem)
  rw [P] at he
  exact ⟨h,by linarith only [he,h,hf,
    mul_le_mul_of_nonneg_right hl (mul_pos hz B.s_pos).le]⟩

lemma large_fee (D : B.Radial) (hg : 3/5≤gamma ℓ B.z) (hl : 3/4≤ℓ)
    (hq : 5/8≤B.z^2) : tax B≤height B/3 := by
  have ht := tilt_pos B
  have hz := B.run.hz
  have hv := B.fp
  have he : B.tiltMap B.z≤5/4*B.z := by
    linarith only [tilt_end B,mul_le_mul_of_nonneg_right hq ht.le,hz]
  have hr : 9/25≤rwgt ℓ B.z := by
    rw [← Mirror.gsq B.run.lt B.run.right]
    nlinarith only [hg]
  obtain ⟨ha,hb⟩ := large_move D hl hq
  have hu : 3*B.F (-B.z)*B.tiltMap B.z≤B.z*B.U B.tiltMap B.z := by
    rw [U,rv]
    have h := mul_le_mul hr hb (by positivity : 0≤5/2*B.F (-B.z)) (by linarith only [hr])
    linarith only [mul_le_mul_of_nonneg_left h hz.le,mul_le_mul_of_nonneg_right ha ht.le,
      mul_le_mul_of_nonneg_left he hv.le,mul_pos hz hv]
  rw [tax,height,div_le_iff₀ (end_pos B)]
  field_simp
  linarith only [hu,mul_le_mul_of_nonneg_left hu D.pos.le]

end PL01.Family.PG.Transfer.Seed.Bank
