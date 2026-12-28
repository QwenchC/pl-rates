import Papers.ContactGlobal
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)

variable {i j : ℤ}

lemma step_small (h : t∈Icc (B.step i) (B.step (i+1))) : |(B.path t).a|≤B.z := by
  rw [B.on_step h]
  simp only [Node.scale,abs_mul,alt_abs,one_mul]
  exact B.tile_small (B.scaled h)

lemma path_small (t : ℝ) : |(B.path t).a|<1 := by
  have h (s : ℝ) (hs : 0<s) : |(B.path s).a|<1 :=
    (B.step_small (Ico_subset_Icc_self (B.selected hs))).trans_lt B.run.ht
  rcases lt_trichotomy t 0 with a|e|a
  · have v := h _ (neg_pos.mpr a)
    simpa [B.reflect,Node.scale] using v
  · simp [e,B.path_zero,Node.origin]
  exact h t a

lemma path_time (t : ℝ) : (B.path t).time p ℓ=t := by
  have h (s : ℝ) (hs : 0<s) : (B.path s).time p ℓ=s := by
    obtain ⟨i,hi⟩ := B.cover hs
    have hh := Ico_subset_Icc_self hi
    rw [B.on_step hh,Node.shift,B.tile_time (B.scaled hh),mul_div_cancel₀ _ (B.cp i).ne']
  rcases lt_trichotomy t 0 with a|e|a
  · have v := h _ (neg_pos.mpr a)
    simpa [B.reflect,Node.shift] using v
  · simp [e,B.path_zero,Node.origin,Node.time]
  exact h t a

def level (s : ℝ) (i : ℤ) := L^i*(B.y0+alt i*s*x0 L)

lemma base (s : ℝ) : B.level s 0=B.y0+s*x0 L := by simp [level,alt]
lemma alt_bound (h : |s|≤B.z) (i : ℤ) : |alt i*s|≤B.z := by
  rw [abs_mul,alt_abs,one_mul];exact h

lemma level_pos (h : |s|≤B.z) (i : ℤ) : 0<B.level s i := by
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp (B.alt_bound h i)).1 B.xp.le
  exact mul_pos (B.cp _) (by linarith only [B.height,h1])

lemma level_rise (h : |s|≤B.z) : Monotone (B.level s) := by
  apply monotone_int_of_le_succ
  intro i
  rw [level,level,alt_succ,zpow_add₀ B.lp.ne',zpow_one,mul_assoc (L^i)]
  apply mul_le_mul_of_nonneg_left _ (B.cp _).le
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (abs_le.mp (B.alt_bound h i)).2 B.xp.le) (by linarith [B.lp] : 0≤1+L)
  linarith only [B.cone,h1]

lemma brackets (h : t∈Icc (B.step i) (B.step (i+1))) :
    B.level (B.path t).a i≤(B.path t).proj ∧
      (B.path t).proj≤B.level (B.path t).a (i+1) := by
  rw [B.on_step h,level,level,alt_succ,zpow_add₀ B.lp.ne',zpow_one]
  have he (N : Node) : (N.scale (L^i) (alt i)).proj=L^i*N.proj := by
    simp only [Node.scale,Node.proj]
    linear_combination -N.a*N.x*L^i*alt_sq i
  rw [he]
  simp only [Node.scale,neg_mul,← mul_assoc (alt i) (alt i),← sq (alt i),alt_sq,one_mul]
  obtain ⟨h1,h2⟩ := B.tile_proj (B.scaled h)
  constructor
  · exact mul_le_mul_of_nonneg_left h1 (B.cp i).le
  simpa only [sub_eq_add_neg,neg_mul,mul_assoc] using mul_le_mul_of_nonneg_left h2 (B.cp i).le

lemma proj_pos (ht : 0<t) : 0<(B.path t).proj := by
  obtain ⟨i,h⟩ := B.cover ht
  have h1 := Ico_subset_Icc_self h
  exact (B.level_pos (B.step_small h1) i).trans_le (B.brackets h1).1
end Seed
end PL01.Family.PG.Transfer
