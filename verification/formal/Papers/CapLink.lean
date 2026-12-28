import Papers.ThresholdBits
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
open BoxProof Plot
lemma val_hiS (w : Plot) (p : Point) :
    (Proof.hiS w).val p=hiS (w.val p) := by
  norm_num [Proof.hiS,hiS,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_loS (w : Plot) (p : Point) :
    (Proof.loS w).val p=loS (w.val p) := by
  norm_num [Proof.loS,loS,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_hiC (w : Plot) (p : Point) :
    (Proof.hiC w).val p=hiC (w.val p) := by
  norm_num [Proof.hiC,hiC,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_hiP (w : Plot) (p : Point) :
    (Proof.hiP w).val p=hiP (w.val p) := by
  norm_num [Proof.hiP,hiP,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_hiV (w : Plot) (p : Point) :
    (Proof.hiV w).val p=hiV (w.val p) := by
  norm_num [Proof.hiV,hiV,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_hiW (w : Plot) (p : Point) :
    (Proof.hiW w).val p=hiW (w.val p) := by
  norm_num [Proof.hiW,hiW,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_loW (w : Plot) (p : Point) :
    (Proof.loW w).val p=loW (w.val p) := by
  norm_num [Proof.loW,loW,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_loD (w t : Plot) (p : Point) :
    (Proof.loD w t).val p=loD (w.val p) (t.val p) := by
  norm_num [Proof.loD,loD,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_loJ (w t : Plot) (p : Point) :
    (Proof.loJ w t).val p=loJ (w.val p) (t.val p) := by
  norm_num [Proof.loJ,loJ,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,val_hiS,val_loS]

lemma val_uPoly (w t : Plot) (p : Point) :
    (Proof.uPoly w t).val p=uPoly (w.val p) (t.val p) := by
  norm_num [Proof.uPoly,uPoly,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

lemma val_hiZ (w t : Plot) (p : Point) :
    (Proof.hiZ w t).val p=hiZ (w.val p) (t.val p) := by
  norm_num [Proof.hiZ,hiZ,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,val_hiS,val_hiC,val_hiP,val_hiV]

lemma val_hiF (w t : Plot) (p : Point) :
    (Proof.hiF w t).val p=hiF (w.val p) (t.val p) := by
  norm_num [Proof.hiF,hiF,Plot.minus,Plot.times,Plot.pow,Plot.numeral,val_loS,val_hiC,val_hiW]

lemma val_hiR (w t : Plot) (p : Point) :
    (Proof.hiR w t).val p=hiR (w.val p) (t.val p) := by
  norm_num [Proof.hiR,hiR,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,val_hiS,val_hiC,val_hiW,val_uPoly,val_hiZ,val_hiF]

lemma val_early (w t : Plot) (p : Point) :
    (Proof.early w t).val p=early (w.val p) (t.val p) := by
  norm_num [Proof.early,early,Plot.minus,Plot.times,Plot.pow,Plot.numeral,val_hiS,val_loW,val_loD,val_loJ,val_hiR]

lemma val_late (w t : Plot) (p : Point) :
    (Proof.late w t).val p=late (w.val p) (t.val p) := by
  norm_num [Proof.late,late,Plot.minus,Plot.times,Plot.numeral,val_loW,val_loD,val_hiR]


end PL01.Family.Relative.Threshold
