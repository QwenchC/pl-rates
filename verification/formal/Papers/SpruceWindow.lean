import Papers.SpruceCoordinate
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

def p₃ := ratio Delta.mark
def p₂ := ratio Gamma.mark
def p₁ := ratio Beta.mark
def pStep := ratio Alpha.mark
def decay (p : ℝ) := (chosen p).decay

theorem pOrder : 0<p₃ ∧ p₃<p₂ ∧ p₂<p₁ ∧ p₁<pStep ∧ pStep<1/2 := by
  obtain ⟨hd,hg,hb,ha,h₁⟩ := ordered
  exact ⟨ratio_pos hd,ratio_mono hd.le hg,ratio_mono (hd.trans hg).le hb,
    ratio_mono ((hd.trans hg).trans hb).le ha,(ratio_mono
      (((hd.trans hg).trans hb).trans ha).le h₁).trans_eq (by norm_num [ratio])⟩

lemma coord_to (he : 0≤e) (hp : p∈Ioo (0:ℝ) 1) :
    coordinate p≤e ↔ p≤ratio e := by
  rw [← not_lt,← not_lt (a:=ratio e)]
  apply not_congr
  constructor
  · intro h;rw [← inverse hp.1.le hp.2];exact ratio_mono he h
  intro h
  by_contra! ht
  have hu := (coordinate_pos hp.1 hp.2).le
  have hv : ratio (coordinate p)≤ratio e :=
    (ht.eq_or_lt.elim (fun h => (congrArg ratio h).le) fun h => (ratio_mono hu h).le)
  rw [inverse hp.1.le hp.2] at hv
  exact h.not_ge hv

lemma coord_from (he : 0≤e) (hp : p∈Ioo (0:ℝ) 1) :
    e≤coordinate p ↔ ratio e≤p := by
  rw [← not_lt,← not_lt (a:=p)]
  have h : coordinate p<e ↔ p<ratio e := by
    constructor
    · intro h; rw [← inverse hp.1.le hp.2];exact ratio_mono (coordinate_pos hp.1 hp.2).le h
    intro h
    by_contra! hh
    rcases hh.eq_or_lt with e'|e'
    · rw [e',inverse hp.1.le hp.2] at h;exact lt_irrefl _ h
    have hi := ratio_mono he e'
    rw [inverse hp.1.le hp.2] at hi
    exact h.not_ge hi.le
  exact not_congr h

end PL01.Family.TwoQuery.Slate
