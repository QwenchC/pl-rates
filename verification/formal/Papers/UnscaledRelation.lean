import Papers.FreeEndpoints
/-! The actual real-valued interpolation relation, in the data space. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.RealSigns.Charts
open Interp Interp.Billiard
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {a l h T u t s v : ℝ} {D : ι → Site E} {i j : ι} {x y : E}

def Fits [CompleteSpace E] (p l : ℝ) (D : ι → Site E) :=
  ∃ F : Smooth E, Realizes F p l (range D)

def level (p : ℝ) := p/(1-p)
variable {p : ℝ}

lemma level_pos (h : 0<p) (hp : p<1) : 0<level p := div_pos h (sub_pos.mpr hp)
lemma level_nn (h : 0≤p) (hp : p<1) : 0≤level p := div_nonneg h (sub_nonneg.mpr hp.le)

lemma level_lt (hl : l<p) (hp : p<1) : level l<level p := by
  rw [level,level,div_lt_div_iff₀ (sub_pos.mpr (hl.trans hp)) (sub_pos.mpr hp)]
  linarith
lemma level_le (hl : l≤p) (hp : p<1) : level l≤level p := by
  rcases hl.eq_or_lt with rfl|h
  · exact le_rfl
  exact (level_lt h hp).le

lemma level_eq (h : p<1) : level p/(1+level p)=p := by
  have e := sub_pos.mpr h
  rw [level];field_simp;ring

lemma representation [CompleteSpace E] [Nonempty ι] (h : 0<p) (hp : p<1) (hl : 0≤l)
    (e : l≤p) (D : ι → Site E) :
    Fits p l D ↔ Free (level p) (level l) D := by
  have hu := level_pos h hp
  have hn := neg_nonpos.mpr (level_nn hl (e.trans_lt hp))
  have hs := sub_nonneg.mpr (level_le e hp)
  have hi := walks_iff hu hn (show 0≤level p + -level l from hs) D
  rw [level_eq hp,neg_neg,sub_neg_eq_add,level_eq (e.trans_lt hp)] at hi
  exact hi.trans (free hu)

lemma gain_eq (h : 0<p) (hp : p<1) (hl : l<p) :
    Anchor.gain (level p) (level l)=√((p-l)/(p*(1-l))) := by
  rw [Anchor.gain,level,level]
  congr 1
  have e := sub_pos.mpr hp
  have he := sub_pos.mpr (hl.trans hp)
  field_simp;ring

end PL01.Family.RealSigns.Charts
