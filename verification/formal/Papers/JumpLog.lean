import Papers.JumpMove
/-! The logarithmic derivative counts distinct real roots, with their test signs. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}

lemma simple (hp : eval x p≠0) (hq : eval x q≠0) :
    jump ((X-C x)*p) q x=2*hue p x*hue q x := by
  have hne : p≠0 := by rintro rfl;simp at hp
  rw [jump_all (mul_ne_zero (X_sub_C_ne_zero _) hne) hq,swing]
  have he {a : ℝ} (L : Filter ℝ) [L.NeBot] (h : L ≤ 𝓝 x) (hs : ∀ᶠ t in L, tint (t-x)=a) :
      edge ((X-C x)*p*q) L=a*hue p x*hue q x := by
    apply edge_eq
    filter_upwards [(steady hp).filter_mono h,(steady hq).filter_mono h,hs] with t u v s
    unfold hue at *
    rw [eval_mul,eval_mul,eval_sub,eval_X,eval_C,tint_mul,tint_mul,s,u,v]
  rw [he (a:=1) (𝓝[>] x) nhdsWithin_le_nhds (Eventually.mono self_mem_nhdsWithin
      fun _ h => tint_pos (sub_pos.mpr h)),
    he (a:= -1) (𝓝[<] x) nhdsWithin_le_nhds (Eventually.mono self_mem_nhdsWithin
      fun _ h => tint_neg (sub_neg.mpr h))]
  ring

lemma simple_any (hp : eval x p≠0) (q : ℝ[X]) :
    jump ((X-C x)*p) q x=2*hue p x*hue q x := by
  by_cases he : eval x q=0
  · obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from he)
    unfold hue
    rw [he,tint_zero,mul_zero,hr,jump_cancel,jump_zero hp]
  exact simple hp he

lemma logarithm (p q : ℝ[X]) (x : ℝ) (hp : p≠0) (he : eval x p=0) :
    jump p (derivative p*q) x=2*hue q x := by
  obtain ⟨r,h,hne⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have hr : eval x r≠0 := fun e => hne (dvd_iff_isRoot.mpr e)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr he).ne'
  rw [hn] at h
  have hd : derivative p*q=(X-C x)^n*((C ((n:ℝ)+1)*r+(X-C x)*derivative r)*q) := by
    rw [h,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,
      sub_zero,Nat.succ_sub_one,pow_succ,Nat.cast_succ]
    ring
  rw [hd,h,pow_succ,mul_assoc,jump_cancel_pow,simple_any hr]
  have hu := tint_pos (by positivity : 0<(n:ℝ)+1)
  have hs : tint (eval x r)*tint (eval x r)=1 := by
    rw [← tint_mul,← sq,tint_pos (sq_pos_of_ne_zero hr)]
  simp only [hue,eval_mul,eval_add,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,
    tint_mul,hu,one_mul]
  linear_combination 2*tint (eval x q)*hs

end PL01.Family.RealSigns
