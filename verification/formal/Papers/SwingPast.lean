import Papers.SwingPair
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)

variable {i j : ℕ} {u : E × ℝ}
lemma pastRaw (hu : u ∈ (O.C.chain D).block j) (h : j < i) : u ∈ (O.C.chain D).K ∧ r^i ≤ u.2 :=
  ⟨subset_closure (mem_iUnion.mpr ⟨_,hu⟩),
    (pow_le_pow_of_le_one O.C.rpos.le O.C.rlt.le (Nat.succ_le_of_lt h)).trans ((O.C.chain D).interval j u hu).1⟩

lemma tiltArc (hu : u ∈ (O.C.chain D).block i) :
    -O.allowance (O.liftY (i+1)) ≤ O.credit D (i+1) u.1 := by
  obtain ⟨h1,h2⟩ := O.pastRaw D hu (Nat.lt_succ_self _)
  have hx := (O.pastAlign D (i+1) h1 h2).2
  have hy := (O.both D hu).2.2
  apply O.nearBalance hx
  unfold deficit
  linarith only [hx,mul_le_mul_of_nonneg_left hy (O.widthPos).le]

lemma tiltTwo (hu : u ∈ (O.C.chain D).block i) :
    -O.allowance (O.liftY (i+2)) ≤ O.credit D (i+2) u.1 := by
  obtain ⟨h1,h2⟩ := O.pastRaw D hu (show i < i+2 by omega)
  apply O.nearBalance (O.pastAlign D (i+2) h1 h2).2
  change O.δ D (i+2) u.1 ≤ _
  rw [δPair]
  exact (add_le_of_nonpos_left (O.δArc D hu)).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (O.chord).le _) (O.y_pos (i+2)).le)

lemma tiltBound (i : ℕ) (hu : u ∈ (O.C.chain D).block j) (h : j < i) :
    -O.allowance (O.liftY i) ≤ O.credit D i u.1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases (show i=j+1 ∨ i=j+2 ∨ j+2 < i by omega) with he|he|he
    · subst i;exact O.tiltArc D hu
    · subst i;exact O.tiltTwo D hu
    obtain ⟨a,rfl⟩ : ∃ a, i=a+2 := ⟨i-2,by omega⟩
    have h0 : 0 ≤ O.allowance (O.liftY (a+2)) :=
      mul_nonneg (mul_nonneg (half_pos O.hd).le (O.widthPos).le) (O.y_pos _).le
    linarith only [ih a (by omega) (by omega),O.tiltPair D a u.1,h0]

lemma tiltBeyond (hu : u ∈ (O.C.chain D).block j) (h : j+2 < i) :
    0 ≤ O.credit D i u.1 := by
  obtain ⟨a,rfl⟩ : ∃ a, i=a+2 := ⟨i-2,by omega⟩
  linarith only [O.tiltBound D a hu (by omega),O.tiltPair D a u.1]

lemma pastOne (hu : u ∈ (O.C.chain D).block i) (hd : 0 < O.δ D (i+1) u.1) :
    O.B*O.δ D (i+1) u.1^2 < (O.c-O.C.z)^2*O.gain D (i+1) u := by
  obtain ⟨h1,h2⟩ := O.pastRaw D hu (Nat.lt_succ_self _)
  obtain ⟨hy,hx⟩ := O.pastAlign D (i+1) h1 h2
  obtain ⟨hb,he⟩ := O.pastScore D hu
  exact O.past_near hy hx hb he hd

lemma pastTwo (hu : u ∈ (O.C.chain D).block i) (hd : 0 < O.δ D (i+2) u.1) :
    O.B*O.δ D (i+2) u.1^2 < (O.c-O.C.z)^2*O.gain D (i+2) u := by
  have hδ : O.δ D (i+2) u.1 ≤ O.δ D (i+2) (O.C.basePt D (i+1)) := by
    rw [δPair,δPair,δEnd]
    exact add_le_add_left (O.δArc D hu) _
  have hg : O.gain D (i+2) ((O.C.chain D).data (i+1)) ≤ O.gain D (i+2) u :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right
      ((O.C.chain D).behind (show i < i+2 by omega) hu) _) (by norm_num)
  have h := O.pastOne D ((O.C.chain D).left (i+1)) (hd.trans_le hδ)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hδ 2) O.B_pos.le)
    (h.trans_le (mul_le_mul_of_nonneg_left hg (sq_nonneg _)))

lemma pastStrict (hm : 0<κ.m) (hu : u ∈ (O.C.chain D).block j) (h : j < i) (hd : 0 < O.δ D i u.1) :
    O.B*O.δ D i u.1^2 < (O.c-O.C.z)^2*O.gain D i u := by
  rcases (show i=j+1 ∨ i=j+2 ∨ j+2 < i by omega) with he|he|he
  · subst i;exact O.pastOne D hu hd
  · subst i;exact O.pastTwo D hu hd
  obtain ⟨h1,h2⟩ := O.pastRaw D hu h
  exact O.past_far hm (O.tiltBeyond D hu he) (O.pastXY D i h1 h2).1 hd


end Orbit

end Relative.ScalePath
end PL01.Family
