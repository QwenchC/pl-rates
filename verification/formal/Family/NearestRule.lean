import Family.LineEscape
/-! Nonattainment after the first nearest minimizer, with all later choices free. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]


variable {κ : Param} {F : Smooth E} {x y z : E} {N : ℕ} {t : ℝ}

/-- Every positive step is tested. A tie is settled in favor of minimum absolute length. -/
def Near (F : Smooth E) (x y : E) := ∃ t, y=step F t x ∧ ∀ h : ℝ, 0 < h →
    F.f y ≤ F.f (step F h x) ∧ (F.f (step F h x) ≤ F.f y → |t| ≤ h)

lemma Near.unique (h : ∀ u : ℝ, 0 < u → F.f (step F u x) ≤ F.f y → step F u x=y) (h0 : ∀ t : ℝ, 0 < t → F.f y ≤ F.f (step F t x))
    (h1 : ∃ t, y=step F t x) : Near F x y := by
  obtain ⟨t,ht⟩ := h1
  by_cases hg : F.g x=0
  · exact ⟨0,by rw [ht,step,step,hg,smul_zero,smul_zero],fun u hu =>
      ⟨h0 u hu,fun _ => (abs_zero.le.trans hu.le)⟩⟩
  refine ⟨t,ht,fun u hu => ⟨h0 u hu,fun hv => ?_⟩⟩
  have he := (h u hu hv).trans ht
  rw [step,step,sub_right_inj] at he
  rw [← smul_left_injective ℝ hg he,abs_of_pos hu]

theorem near_two (hx : 1 < κ.Xi) (hp : PL F κ.p) (hl : Strong F κ.lower)
    (hn : ∀ u,0 ≤ F.f u) (h0 : 0 < F.f x) (h1 : Near F x y) :
    F.f (step F (1+κ.d) y) < κ.Q^2*F.f x := by
  obtain ⟨t,ht,hu⟩ := h1
  have hd := add_pos zero_lt_one κ.dpos
  have hy := hu _ hd
  have h2 := κ.star_bound hp hl hn x
  have h3 := κ.star_bound hp hl hn y
  by_contra! h
  rw [pow_two,mul_assoc] at h
  have hh : F.f y=κ.Q*F.f x := le_antisymm (hy.1.trans h2)
    (le_of_mul_le_mul_left (h.trans h3) κ.Qpos)
  have hm : F.f (step F (1+κ.d) x) ≤ F.f y := h2.trans_eq hh.symm
  have T : Tight κ F x (step F (1+κ.d) x) :=
    ⟨hp,hl,hn,h0,rfl,(le_antisymm hm hy.1).trans hh⟩
  have hs := T.nearest (hy.2 hm) (ht ▸ hy.1 : F.f (step F t x) ≤ _)
  rw [hs] at ht
  have H : Tight κ F x y := ⟨hp,hl,hn,h0,ht,hh⟩
  have J : Tight κ F y (step F (1+κ.d) y) :=
    ⟨hp,hl,hn,H.pos_y,rfl,le_antisymm h3 (by rw [hh];exact h)⟩
  obtain ⟨s,hs',hb⟩ := H.escape J hx
  exact hb.not_ge (hu s (hd.trans hs')).1

theorem near_chain (hx : 1 < κ.Xi) (hp : PL F κ.p) (hl : Strong F κ.lower)
    (hn : ∀ u,0 ≤ F.f u) (X : ℕ → E) (h0 : 0 < F.f (X 0)) (h1 : Near F (X 0) (X 1))
    (hN : 2 ≤ N)
    (hu : ∀ i < N, F.f (X (i+1)) ≤ F.f (step F (1+κ.d) (X i))) :
    F.f (X N) < κ.Q^N*F.f (X 0) := by
  induction N,hN using Nat.le_induction with
  | base => exact (hu 1 (by decide)).trans_lt (near_two hx hp hl hn h0 h1)
  | succ N hn' ih =>
    rw [pow_succ',mul_assoc]
    exact ((hu N (Nat.lt_succ_self N)).trans (κ.star_bound hp hl hn _)).trans_lt
      (mul_lt_mul_of_pos_left (ih (fun i hi => hu i (Nat.lt_succ_of_lt hi))) κ.Qpos)

#print axioms near_chain
end PL01.Family
