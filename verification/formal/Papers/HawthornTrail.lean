import Papers.HawthornCondition
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Star.Play Finset
variable {N i j k l : ℕ} {δ x y : ℝ} {p q : Ix N} {D M : Mat N}
  {U : Block (N+1)} {s : Source (N+1)}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Ix N → E} {F : Smooth E}

omit [FiniteDimensional ℝ E] in
lemma covers_gap (v : s.Verified) (hg : Gram s.bigger G)
    {a : Jet (Ix N)} {r : Run (N+1)}
    (hr : r.init.Launched s.bigger) (h : Route s.bigger s.delta (r.finish s.step).g.mask a)
    (ha : Tied (r.finish s.step).state a)
    (hc : allFin (sufficesAt s i r)=true) (j : Ix N) :
    a.gap j ≤ Star.gap i s.table s.bigger j := by
  have hj := of_all hc j
  simp only [sufficesAt] at hj
  split at hj
  next he =>
    rw [h.keep v.big.symmetric (Guess.mem _ |>.mpr hj)]
    rw [←gap_pin, pin, ite_eq_right (show j ∉ Star.free N i from by
      rw [free_mem]; tauto)]
  have hx := (((ha.time.sq.div Cell.two rfl).sub
    (v.hδ.mul (apply_ok s.expanded ha.path j))).sub
      (hr.speed.sq.div Cell.two rfl)).le
    (v.hδ.sq.mul (s.increments.residual s.expanded i j.val)) hj
  have hh := h.budget hg v.hd j
  rw [motion,real_inner_smul_right,hg.apply_vec] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos v.hd)
  rw [Star.gap]
  linarith only [hh,hx]

omit [FiniteDimensional ℝ E] in
lemma Available.row (v : Available s) (hi : i < N) (hg : Gram s.bigger G) :
    0 ≤ height s.delta s.table s.bigger i ∧
    ∃ X, Test G s.delta (√(2*height s.delta s.table s.bigger i)) (Star.gap i s.table s.bigger) X := by
  obtain ⟨r,hr⟩ := v.rows _ hi
  simp only [accepted,Bool.and_eq_true] at hr
  obtain ⟨⟨⟨hs,h₁⟩,h₂⟩,h₃⟩ := hr
  have w := v.verified
  obtain ⟨hh,a,ha,hb⟩ := Run.valid w.big s.expanded w.hd w.hδ hs
  have hT := (Cell.two.mul (height_ok w i)).le hb.time.sq h₂
  have hu := Real.sqrt_le_iff.mpr ⟨(ha.tp w.hd).le,hT⟩
  obtain ⟨X,hX⟩ := ha.feasible hg w.hd (sqrt_nonneg _) hu
  refine ⟨(height_ok w i).nn h₁,X,hX.stop,hX.lip,fun u h j => ?_⟩
  exact (hX.paid u h j).trans (add_le_add (mul_le_mul_of_nonneg_left
    (covers_gap w hg hh ha hb h₃ j) (sq_nonneg _)) le_rfl)

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
