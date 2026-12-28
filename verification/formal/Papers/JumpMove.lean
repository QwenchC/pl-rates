import Papers.SignJump
/-! Reciprocity and positive pseudo-division, including at common and multiple roots. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}

lemma jump_pair (hp : p≠0) (hq : q≠0) (x : ℝ) :
    jump p q x+jump q p x=swing (p*q) x := by
  induction p using (measure (fun p : ℝ[X] => p.natDegree)).wf.induction generalizing q with
  | h p ih =>
    by_cases he : eval x p=0
    · by_cases hf : eval x q=0
      · obtain ⟨p,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from he)
        obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from hf)
        have h1 := right_ne_zero_of_mul hp
        have h2 := right_ne_zero_of_mul hq
        rw [jump_cancel,jump_cancel,swing_cancel]
        apply ih _ _ h1 h2
        change p.natDegree < ((X-C x)*p).natDegree
        rw [natDegree_mul (X_sub_C_ne_zero _) h1,natDegree_X_sub_C];omega
      rw [jump_zero hf,jump_all hp hf,add_zero]
    rw [jump_zero he,jump_all hq he,zero_add,mul_comm]

lemma jump_move (hc : 0<a) (p q r : ℝ[X]) (x : ℝ) :
    jump p (C a*q+r*p) x=jump p q x := by
  induction p using (measure (fun p : ℝ[X] => p.natDegree)).wf.induction generalizing q with
  | h p ih =>
    by_cases hp : p=0
    · simp [hp]
    by_cases he : eval x p=0
    · by_cases hf : eval x q=0
      · obtain ⟨p,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from he)
        obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from hf)
        have h1 := right_ne_zero_of_mul hp
        rw [show C a*((X-C x)*q)+r*((X-C x)*p)=(X-C x)*(C a*q+r*p) by ring,
          jump_cancel,jump_cancel]
        apply ih
        change p.natDegree < ((X-C x)*p).natDegree
        rw [natDegree_mul (X_sub_C_ne_zero _) h1,natDegree_X_sub_C];omega
      have h1 : eval x (C a*q+r*p)≠0 := by
        simp only [eval_add,eval_mul,eval_C,he,mul_zero,add_zero]
        exact mul_ne_zero hc.ne' hf
      rw [jump_all hp h1,jump_all hp hf]
      apply swing_congr
      apply Eventually.filter_mono nhdsWithin_le_nhds
      filter_upwards [steady h1,steady hf] with t ht hu
      simp only [hue,eval_mul,tint_mul] at ht hu ⊢
      rw [ht,hu,eval_add,eval_mul,eval_mul,eval_C,he,mul_zero,add_zero,tint_mul,tint_pos hc,one_mul]
    rw [jump_zero he,jump_zero he]

end PL01.Family.RealSigns
