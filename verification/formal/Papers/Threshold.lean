import Family.SuperBand
/-! The two thresholds in IV, Theorem 1(iii), including existence,
uniqueness and the sign on the full lower branch. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β : ℝ}


def test (p ℓ β : ℝ) := (2*β-1)*(β-ℓ-ℓ*(1-β)) - 2*p*(1-β)^2

def floorStep (ℓ : ℝ) := max (1/2) ((1+ℓ)/2)

lemma test_alt (p ℓ β : ℝ) :
    test p ℓ β = β*(2*β-1-ℓ) - 2*(p-ℓ)*(1-β)^2 := by unfold test; ring

lemma strict_cut (hl : ℓ < 1) :
    floorStep ℓ < cut ℓ ∧ cut ℓ < 1 := by
  let r := √(1+(1-ℓ)^2)
  have hn : 0 ≤ r := sqrt_nonneg _
  have hs : r^2 = 1+(1-ℓ)^2 := sq_sqrt (by positivity)
  have hr : 1 < r := by nlinarith [sq_pos_of_pos (sub_pos.mpr hl)]
  have hd : 1-ℓ < r := by nlinarith
  have hu : r < 2-ℓ := by nlinarith
  change max (1/2:ℝ) ((1+ℓ)/2) < (ℓ+r)/2 ∧ (ℓ+r)/2 < 1
  exact ⟨max_lt (by linarith) (by linarith),by linarith⟩

lemma negative_test (hp : 0 < p) (hl : ℓ < p)
    (hb : (1/2:ℝ) ≤ β) (hf : β ≤ floorStep ℓ) (hb' : β < 1) :
    test p ℓ β < 0 := by
  rcases le_max_iff.mp hf with he|he
  · rw [le_antisymm he hb,test]
    linarith
  rw [test_alt]
  exact sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos
    (by linarith) (by linarith)) (mul_pos (by linarith) (sq_pos_of_pos (by linarith))))

lemma test_increasing (hl : ℓ ≤ p) :
    StrictMonoOn (test p ℓ) (Icc (floorStep ℓ) 1) := by
  intro x hx y hy hxy
  obtain ⟨h1,h2⟩ := max_le_iff.mp hx.1
  rw [test_alt,test_alt]
  have h : x*(2*x-1-ℓ) < y*(2*y-1-ℓ) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hxy.le (by linarith))
    exact mul_lt_mul_of_pos_left (by linarith) (by linarith)
  have ha := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ 1-y by linarith only [hy.2])
    (show 1-y ≤ 1-x by linarith) 2) (show 0 ≤ 2*(p-ℓ) by linarith)
  linarith only [h,ha]

lemma positive_test (hu : p ≤ 1) (hl : ℓ < 1) :
    0 < test p ℓ (cut ℓ) := by
  have hh := strict_cut hl
  have h : 0 < 2*cut ℓ-1 := by linarith only [lt_of_le_of_lt (le_max_left _ _) hh.1]
  have hs := (cut_spec (β:=cut ℓ) hl.le).2.2.2.2
  rw [sub_self,zero_mul] at hs
  have hd := sub_pos.mpr hh.2
  have H := mul_pos hd (mul_pos (sub_pos.mpr hl) h)
  have H' := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (1-cut ℓ))
  unfold test
  linarith only [hs,H,H']

theorem lower_threshold (hp : 0 < p) (hu : p < 1) (hl : ℓ < p) :
    ∃! t : ℝ, t ∈ Ioo (floorStep ℓ) (cut ℓ) ∧ test p ℓ t = 0 := by
  have hh := strict_cut (hl.trans hu)
  have h0 : test p ℓ (floorStep ℓ) < 0 := negative_test hp hl (le_max_left _ _) le_rfl (hh.1.trans hh.2)
  have h1 := positive_test hu.le (hl.trans hu)
  have hc : Continuous (test p ℓ) := by unfold test; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hh.1.le hc.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨h0.le,h1.le⟩)
  have h2 : floorStep ℓ ≠ t := by intro h; rw [h,he] at h0;exact lt_irrefl _ h0
  have h3 : t ≠ cut ℓ := by intro h; rw [← h,he] at h1;exact lt_irrefl _ h1
  refine ⟨t,⟨⟨ht.1.lt_of_ne h2,ht.2.lt_of_ne h3⟩,he⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  exact (test_increasing hl.le).injOn ⟨hy.1.le,(hy.2.trans hh.2).le⟩
    ⟨ht.1,ht.2.trans hh.2.le⟩ (hy'.trans he.symm)

theorem long_exact {t : ℝ} (hp : 0 < p) (hu : p < 1) (hl : ℓ < p)
    (h : t ∈ Ioo (floorStep ℓ) (cut ℓ)) (ht : test p ℓ t = 0) :
    SharpBand (E:=E) p ℓ (Ioc 0 t) (fun β => ((1-β)/β)^2) := by
  have hc := h.2.trans (strict_cut (hl.trans hu)).2
  have hs : Ioc (0:ℝ) t ⊆ {β | 0 < β ∧ β < 1 ∧ (β ≤ 1/2 ∨
        (2*β-1)*(β-ℓ-ℓ*(1-β)) ≤ 2*p*(1-β)^2)} := by
    rintro b ⟨hb,hb'⟩
    refine ⟨hb,hb'.trans_lt hc,?_⟩
    rcases le_or_gt b (1/2) with h0|h0
    · exact Or.inl h0
    right
    apply sub_nonpos.mp
    change test p ℓ b ≤ 0
    rcases le_or_gt b (floorStep ℓ) with he|he
    · exact (negative_test hp hl h0.le he (hb'.trans_lt hc)).le
    exact ((test_increasing hl.le).monotoneOn ⟨he.le,hb'.trans hc.le⟩
      ⟨h.1.le,hc.le⟩ hb').trans ht.le
  have H := last_sharp (E:=E) hp hu.le (hl.trans hu).le
  obtain ⟨A,ha,h0,h1,h2⟩ := H.2
  exact ⟨fun B hB b hb => H.1 B hB b (hs hb),A,ha,h0,h1,fun b hb => h2 b (hs hb)⟩
end PL01.Family.PG
