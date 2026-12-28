import Papers.ModeFlux
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable (B : Seed p ℓ β L)

def ceiling (t : ℝ) := (1+|t*B.F t-ℓ*B.S t|)/(B.F t*w t)
lemma cont_w (t : ℝ) : ContinuousAt w t := by unfold w;fun_prop
lemma cont_n (ℓ t : ℝ) : ContinuousAt (n ℓ) t := by unfold n;fun_prop
lemma cont_F (ht : t∈B.arcSet) : ContinuousAt B.F t :=
  (B.run.df t (B.run.inside_arc ht)).continuousAt
lemma cont_S (ht : t∈B.arcSet) : ContinuousAt B.S t :=
  (B.run.ds t (B.run.inside_arc ht)).continuousAt
lemma cont_ceil : ContinuousOn B.ceiling B.arcSet := by
  intro t ht
  have hf := B.cont_F ht
  have hs := B.cont_S ht
  exact (ContinuousAt.div (continuousAt_const.add
    (((continuousAt_id.mul hf).sub (hs.const_mul ℓ)).abs))
    (hf.mul (cont_w t)) (mul_pos (B.f_pos ht) (wpos (B.run.inside_arc ht))).ne').continuousWithinAt

lemma uniform : ∃ C : ℝ, 0≤C ∧ ∀ t∈B.arcSet,B.ceiling t≤C := by
  obtain ⟨z,_,h⟩ := isCompact_Icc.exists_isMaxOn (s:=B.arcSet) ⟨B.z,B.last_mem⟩ B.cont_ceil
  exact ⟨max 0 (B.ceiling z),le_max_left _ _,fun t ht => (h ht).trans (le_max_right _ _)⟩
lemma speed {c C : ℝ} (k : ℝ) (ht : t∈B.arcSet) (hc : c≤1) (he : B.ceiling t≤C) :
    (B.flow k).l t*c≤C*B.S t ∧
      (B.flow k).ds t ≤ ((B.flow k).u t+ℓ*(B.flow k).l t)*B.S t+C*B.S t := by
  have hs := (B.run.nn t ht).1
  have h := mul_pos (B.f_pos ht) (wpos (B.run.inside_arc ht))
  have h1 := (div_le_iff₀ h).mp he
  have h2 := le_trans hc (le_trans (le_add_of_nonneg_right
    (abs_nonneg (t*B.F t-ℓ*B.S t))) h1)
  have h3 := (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans h1)
  simp only [Action.Modes.ds,flow]
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_left h2 hs]
  rw [add_mul,add_assoc,add_le_add_iff_left,mul_comm ℓ, mul_assoc,
    ← sub_le_iff_le_add',← mul_sub,div_mul_eq_mul_div,div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_left h3 hs]
end Seed
end PL01.Family.PG.Transfer
