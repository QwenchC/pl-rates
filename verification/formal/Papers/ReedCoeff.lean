import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
set_option maxHeartbeats 1200000

lemma val_cNS0 (r y : Plot) (pnt : Point) :
    (Calc.cNS0 r y).val pnt=cNS0 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cNS0,cNS0,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cNS0 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cNS0 (r t') (y t')) := by
  unfold cNS0
  fun_prop

lemma val_cNS1 (r y : Plot) (pnt : Point) :
    (Calc.cNS1 r y).val pnt=cNS1 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cNS1,cNS1,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cNS1 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cNS1 (r t') (y t')) := by
  unfold cNS1
  fun_prop

lemma val_cNS2 (r y : Plot) (pnt : Point) :
    (Calc.cNS2 r y).val pnt=cNS2 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cNS2,cNS2,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cNS2 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cNS2 (r t') (y t')) := by
  unfold cNS2
  fun_prop

lemma val_cNH0 (r y : Plot) (pnt : Point) :
    (Calc.cNH0 r y).val pnt=cNH0 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cNH0,cNH0,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cNH0 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cNH0 (r t') (y t')) := by
  unfold cNH0
  fun_prop

lemma val_cNH1 (r y : Plot) (pnt : Point) :
    (Calc.cNH1 r y).val pnt=cNH1 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cNH1,cNH1,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cNH1 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cNH1 (r t') (y t')) := by
  unfold cNH1
  fun_prop

lemma val_cNH2 (r y : Plot) (pnt : Point) :
    (Calc.cNH2 r y).val pnt=cNH2 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cNH2,cNH2,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cNH2 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cNH2 (r t') (y t')) := by
  unfold cNH2
  fun_prop

lemma val_cNH3 (r y : Plot) (pnt : Point) :
    (Calc.cNH3 r y).val pnt=cNH3 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cNH3,cNH3,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cNH3 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cNH3 (r t') (y t')) := by
  unfold cNH3
  fun_prop

lemma val_cPS0 (r y : Plot) (pnt : Point) :
    (Calc.cPS0 r y).val pnt=cPS0 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cPS0,cPS0,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cPS0 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cPS0 (r t') (y t')) := by
  unfold cPS0
  fun_prop

lemma val_cPS1 (r y : Plot) (pnt : Point) :
    (Calc.cPS1 r y).val pnt=cPS1 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cPS1,cPS1,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cPS1 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cPS1 (r t') (y t')) := by
  unfold cPS1
  fun_prop

lemma val_cPS2 (r y : Plot) (pnt : Point) :
    (Calc.cPS2 r y).val pnt=cPS2 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cPS2,cPS2,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cPS2 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cPS2 (r t') (y t')) := by
  unfold cPS2
  fun_prop

lemma val_cPH0 (r y : Plot) (pnt : Point) :
    (Calc.cPH0 r y).val pnt=cPH0 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cPH0,cPH0,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cPH0 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cPH0 (r t') (y t')) := by
  unfold cPH0
  fun_prop

lemma val_cPH1 (r y : Plot) (pnt : Point) :
    (Calc.cPH1 r y).val pnt=cPH1 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cPH1,cPH1,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cPH1 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cPH1 (r t') (y t')) := by
  unfold cPH1
  fun_prop

lemma val_cPH2 (r y : Plot) (pnt : Point) :
    (Calc.cPH2 r y).val pnt=cPH2 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cPH2,cPH2,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cPH2 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cPH2 (r t') (y t')) := by
  unfold cPH2
  fun_prop

lemma val_cPH3 (r y : Plot) (pnt : Point) :
    (Calc.cPH3 r y).val pnt=cPH3 (r.val pnt) (y.val pnt) := by
  norm_num [Calc.cPH3,cPH3,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cPH3 {B : Type*} [TopologicalSpace B] {r y : B → ℝ}
    (hr : Continuous r) (hy : Continuous y) :
    Continuous (fun t' => cPH3 (r t') (y t')) := by
  unfold cPH3
  fun_prop

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
