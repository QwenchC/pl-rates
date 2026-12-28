import Papers.ContactGlue
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)

variable {i j : ℤ}

variable (hk : 0<k) (he : (1-p)*k^2=p-ℓ)
include hk he

lemma bound (q : Readout) :
    ∃ C : ℝ, 0<C ∧ ∀ t, 0<t → t≤B.A → |q.val p ℓ k (B.path t)|≤C*t := by
  let f (s : ℝ) := |q.val p ℓ k (B.tile s)|/s
  have ht := B.ordered.le.trans B.space
  have hc : ContinuousOn f (Icc B.A (L*B.A)) :=
    (show ContinuousOn (fun s => q.val p ℓ k (B.tile s)) _ from fun _ h =>
      (B.tile_deriv hk he q h).continuousWithinAt).abs.div continuousOn_id
        (fun _ h => (B.ap.trans_le h.1).ne')
  obtain ⟨u,hu,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc
  have hn : 0≤f u := div_nonneg (abs_nonneg _) (B.ap.le.trans hu.1)
  refine ⟨f u+1,by positivity,?_⟩
  intro t hp ht
  obtain ⟨i,hi⟩ := B.cover hp
  have hd : L^i≤1 := (mul_le_mul_iff_left₀ B.ap).mp (by rw [one_mul];exact hi.1.trans ht)
  have hc := B.cp i
  have h1 := B.scaled (Ico_subset_Icc_self hi)
  have h2 := (div_le_iff₀ (B.ap.trans_le h1.1)).mp
    (show f (t/L^i)≤f u+1 from (hmax h1).trans (le_add_of_nonneg_right zero_le_one))
  have h3 := q.bounded (L^i) (alt_sq i) ((abs_of_pos hc).trans_le hd)
  rw [B.on_step (Ico_subset_Icc_self hi),q.val_scale _ _ _ _ (alt_sq i),abs_mul,abs_mul,
    abs_of_pos hc,mul_assoc]
  calc
    _ ≤ L^i*((f u+1)*(t/L^i)) := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) h3).trans h2) hc.le
    _ = _ := by field_simp

lemma global_cont (q : Readout) : Continuous (fun t => q.val p ℓ k (B.path t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : t=0
  · subst t
    obtain ⟨C,hC,hf⟩ := B.bound hk he q
    have H (s : ℝ) (hs : |s|<B.A) : |q.val p ℓ k (B.path s)|≤C*|s| := by
      rcases lt_trichotomy s 0 with a|e|a
      · rw [abs_of_neg a] at hs ⊢
        have ha := hf _ (neg_pos.mpr a) hs.le
        rw [B.reflect,q.val_scale _ _ _ _ (show (-1:ℝ)^2=1 by norm_num)] at ha
        have heq : |(-1)*q.jac (-1) (-1)|=1 := by cases q <;> norm_num [Readout.jac]
        rwa [abs_mul,heq,one_mul] at ha
      · simp [e,B.path_zero,q.q_zero]
      rw [abs_of_pos a] at hs ⊢
      exact hf s a hs.le
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨min B.A (ε/C),lt_min B.ap (div_pos hε hC),?_⟩
    intro s hs
    rw [Real.dist_eq,sub_zero,lt_min_iff] at hs
    simp only [B.path_zero,q.q_zero,Real.dist_eq,sub_zero]
    exact (H s hs.1).trans_lt ((lt_div_iff₀' hC).mp hs.2)
  exact (B.global_deriv hk he q h).continuousAt
end Seed
end PL01.Family.PG.Transfer
