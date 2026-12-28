import Papers.JuncoTable
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Columns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {p ℓ z t x y r : ℝ} {k n : ℕ} {L : Frame p ℓ}

variable {u v b c : ℝ}

lemma Best.unique (H : Best p ℓ b u) (G : Best p ℓ c v) : b=c ∧ u=v := by
  obtain ⟨hb,h,h₁⟩ := H
  obtain ⟨hc,g,g₁⟩ := G
  have he : b=c := by
    by_contra hn
    have hi := h₁ c hc (Ne.symm hn) 1 one_pos
    have hj := g₁ b hb hn 1 one_pos
    rw [(g 1).csSup_eq] at hi
    rw [(h 1).csSup_eq] at hj
    exact hi.not_ge hj.le
  subst c
  exact ⟨rfl,by simpa using (h 1).unique (g 1)⟩

/-- The introductory example. The ten-place value 0.2644064104 is
    rounded to nearest. It is strictly greater than the exact optimum. -/
theorem at_two_thirds :
    ∃ β R, Best (2/3) 0 β R ∧
      1/β∈Ioo 1.42070826081183168699 1.42070826081183168700 ∧
      R∈Ioo 0.26440641036644899217 0.26440641036644899218 ∧
      R<0.2644064104 ∧ |R-0.2644064104|<1/(2*10^10) := by
  obtain ⟨β,R,H,hb,hr⟩ := Item6.example_value
  exact ⟨β,R,H,hb,hr,by linarith [hr.2],abs_lt.mpr (by constructor <;> linarith [hr.1,hr.2])⟩

theorem fixed_gap :
    1/4<(152:ℝ)/605 ∧
    152/605< sSup (Outer.ratios (2/3) 0 (2/3) 1) ∧
    sSup (Outer.ratios (2/3) 0 (2/3) 1)∈Ioo 0.28540037992769029887 0.28540037992769029888 := by
  obtain ⟨R,h,H⟩ := Fixed.example_value
  rw [(H 1).csSup_eq,pow_one]
  exact ⟨by norm_num,by linarith [h.1],h⟩

end PL01.Family.PG.Transfer.Columns
