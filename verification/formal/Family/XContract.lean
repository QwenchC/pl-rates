import Family.XSharp
/-! Exact stability region and iteration with new adversarial errors. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

lemma factor_nonneg (H : Valid p ℓ) (he : 0 ≤ e) (h : ℝ) : 0 ≤ factorSq p ℓ h e := by
  obtain ⟨G,v,_,_,hn,_,hv,hg⟩ := (sharp (E:=Plane) H he h).2
  exact nonneg_of_mul_nonneg_left ((hn _).trans (hg 0).2.le) hv

theorem contracts (H : Valid p ℓ) (he : 0 ≤ e) :
    factorSq p ℓ h e < 1 ↔ 0<h ∧ h*(1+e)<2 ∧ e<1 := by
  rw [← stable_iff he]
  constructor
  · intro hx
    have ht := (unique (sharp H he h).1 (radial_hit H he h)).trans_lt hx
    nlinarith only [ht]
  · intro hs
    obtain ⟨F,v,hp,_,hn,_,hv,hg⟩ := (sharp (E:=Plane) H he h).2
    obtain ⟨hy,hf⟩ := hg 0
    let x := v 0
    let y := v (0+1)
    have hr : ‖y-(x-F.g x)‖ ≤ amp h e*‖F.g x‖ := by
      rw [show y-(x-F.g x)=y-(x-h • F.g x)+(1-h) • F.g x by module]
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,amp,add_mul,add_comm]
      exact add_le_add le_rfl hy
    have hp' : 0 < ‖F.g x‖ := by
      have h' := (mul_pos (mul_pos (by norm_num) H.hp) hv).trans_le (hp x)
      exact lt_of_le_of_ne (norm_nonneg _) (by intro h; rw [← h] at h';norm_num at h')
    have hsq := pow_lt_pow_left₀ (hr.trans_lt (mul_lt_of_lt_one_left hp' hs)) (norm_nonneg _) (by decide : 2≠0)
    apply lt_of_mul_lt_mul_right _ hv.le
    rw [← hf,one_mul]
    change F.f y<F.f x
    linarith only [hsq,upper_quad F x y]

lemma iterate (U : Bound E p ℓ h e r) (hr : 0≤r)
    (hp : PL F p) (hg : Strong F ℓ) (hn : ∀ u, 0 ≤ F.f u)
    (v : ℕ → E) (N : ℕ) (hv : ∀ i<N, Step F.g h e (v i) (v (i+1))) :
    F.f (v N) ≤ r^N*F.f (v 0) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (U F hp hg hn _ _ (hv n (Nat.lt_succ_self n))).trans
      (mul_le_mul_of_nonneg_left (ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))) hr)
end Relative
end PL01.Family
