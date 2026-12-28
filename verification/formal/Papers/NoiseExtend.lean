import Papers.NoiseTailTest
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {R : Ray}

/-! A constant extension suffices. Move row 1's source height to its
support coordinate using the factor 1+1. Its radius stays unchanged. -/

def after (r : Row) : Row := ⟨0,r.p+2*r.l,r.r,0⟩
def Ray.extend (R : Ray) : Ray :=
  { R with row := fun i => if i≤1 then R.row i else after (R.row 1) }

lemma new_source {s t : Row} (h : Cross 1 j s t)
    (hs : 0≤ s.l) (ht : 0≤ t.e) (hi : 1< i) (hj : j∈Ioc (0:ℚ) 1) :
    Cross i j (after s) t := by
  have hi' : 0≤(i:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hi.le)
  have hj' : 0≤1-(j:ℝ) := sub_nonneg.mpr (by exact_mod_cast hj.2)
  have hj₀ : 0<(j:ℝ) := by exact_mod_cast hj.1
  simp only [Cross,after,Rat.cast_sub,Rat.cast_one] at h ⊢
  linear_combination h+(1-(j:ℝ))*hs+(1+(j:ℝ))*((i:ℝ)-1)*ht

lemma new_target {s t : Row} (h : Cross i 1 s t)
    (hs : 0≤ s.l) (ht : 0≤ t.e) (hi : i≤1) (hj : 1<j) :
    Cross i j s (after t) := by
  have hi' : 0≤1-(i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hi)
  have hj' : 0≤(j:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hj.le)
  simp only [Cross,after,Rat.cast_sub,Rat.cast_one] at h ⊢
  linear_combination h+((j:ℝ)-1)*hs+2*(1-(i:ℝ))*ht

theorem extend_long (F : Short R) (hv : 2898/100 ≤ R.val) : Long R.extend := by
  have h₁ : (1:ℚ)∈Ioc (0:ℚ) 1 := ⟨zero_lt_one,le_rfl⟩
  obtain ⟨hl,hr,he⟩ := F.pos _ h₁
  refine ⟨F.cost,F.disk,?_,?_,?_,?_⟩
  · intro i hi
    simp only [Ray.extend]
    split
    · next h => exact F.pos _ ⟨hi,h⟩
    exact ⟨le_rfl,hr,le_rfl⟩
  · intro i hi
    simp only [Ray.extend]
    split
    · next h => exact F.goal _ ⟨hi,h⟩
    next h =>
      have ht := F.goal _ h₁
      have hx := away (z:=(i:ℝ)) (x_bound F hv) (by exact_mod_cast (not_le.mp h).le)
      have ha := ap
      have hX := xp
      simp only [Target,after,Rat.cast_one,one_mul,one_pow,mul_zero,add_zero] at ht ⊢
      linear_combination ht+a*X*hx+2*hl
  · intro i hi j hj
    simp only [Ray.extend]
    split <;> split
    · next f g => exact F.cross _ ⟨hi,f⟩ _ ⟨hj,g⟩
    · next f g => exact new_target (F.cross _ ⟨hi,f⟩ _ h₁) (F.pos _ ⟨hi,f⟩).1 he f (not_le.mp g)
    · next f g => exact new_source (F.cross _ h₁ _ ⟨hj,g⟩) hl (F.pos _ ⟨hj,g⟩).2.2 (not_le.mp f) ⟨hj,g⟩
    simp [Cross,after,sq]
  intro j hj
  change Cross 0 j R.far (if j≤1 then R.row j else after (R.row 1))
  split
  · next h => exact F.far _ ⟨hj,h⟩
  next h => exact new_target (F.far _ h₁) F.cost he zero_le_one (not_le.mp h)

lemma extend_value (F : Short R) : ∃ D : Ray, Long D ∧ R.val≤D.val := by
  rcases le_total (2898/100) R.val with h|h
  · exact ⟨_,extend_long F h,le_rfl⟩
  exact ⟨_,sample_ok,h.trans sample_score.le⟩

theorem lower (hc : 0≤c) : C+c*slope ≤ H c := by
  rcases hc.eq_or_lt with h|h
  · simp [← h,at_zero]
  rw [← le_sub_iff_add_le',mul_comm c,← le_div_iff₀ h]
  apply csSup_le (show rates.Nonempty from ⟨_,_,short_sample,rfl⟩)
  rintro _ ⟨R,F,rfl⟩
  obtain ⟨D,G,he⟩ := extend_value F
  rw [le_div_iff₀ h]
  linarith only [along G hc,mul_le_mul_of_nonneg_left he hc]

end PL01.Family.Coin.Noise
