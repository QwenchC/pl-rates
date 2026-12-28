import Papers.BankPlots
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank.Cert
open BoxProof Plot
set_option maxHeartbeats 2000000

lemma eval_eR (w n : Plot) (o : Point) :
    (Calc.eR w n).val o=eR (w.val o) (n.val o) := by
  norm_num [Calc.eR,eR,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_eR {D : Type*} [TopologicalSpace D] {w n : D → ℝ}
    (hw : Continuous w) (hn : Continuous n) :
    Continuous (fun t => eR (w t) (n t)) := by
  unfold eR
  fun_prop

lemma eval_pR (w n : Plot) (o : Point) :
    (Calc.pR w n).val o=pR (w.val o) (n.val o) := by
  norm_num [Calc.pR,pR,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_pR {D : Type*} [TopologicalSpace D] {w n : D → ℝ}
    (hw : Continuous w) (hn : Continuous n) :
    Continuous (fun t => pR (w t) (n t)) := by
  unfold pR
  fun_prop

lemma eval_ww (q y : Plot) (o : Point) :
    (Calc.ww q y).val o=ww (q.val o) (y.val o) := by
  norm_num [Calc.ww,ww,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_ww {D : Type*} [TopologicalSpace D] {q y : D → ℝ}
    (hq : Continuous q) (hy : Continuous y) :
    Continuous (fun t => ww (q t) (y t)) := by
  unfold ww
  fun_prop

lemma eval_nn (q ℓ y : Plot) (o : Point) :
    (Calc.nn q ℓ y).val o=nn (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.nn,nn,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_nn {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => nn (q t) (ℓ t) (y t)) := by
  unfold nn
  fun_prop

lemma eval_gg (q y : Plot) (o : Point) :
    (Calc.gg q y).val o=gg (q.val o) (y.val o) := by
  norm_num [Calc.gg,gg,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_gg {D : Type*} [TopologicalSpace D] {q y : D → ℝ}
    (hq : Continuous q) (hy : Continuous y) :
    Continuous (fun t => gg (q t) (y t)) := by
  unfold gg
  fun_prop

lemma eval_cc (q ℓ y : Plot) (o : Point) :
    (Calc.cc q ℓ y).val o=cc (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.cc,cc,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_ww,eval_nn,eval_gg]

@[fun_prop] lemma cont_cc {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => cc (q t) (ℓ t) (y t)) := by
  unfold cc
  fun_prop

lemma eval_sBot (q ℓ y : Plot) (o : Point) :
    (Calc.sBot q ℓ y).val o=sBot (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.sBot,sBot,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_ww,eval_nn]

@[fun_prop] lemma cont_sBot {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => sBot (q t) (ℓ t) (y t)) := by
  unfold sBot
  fun_prop

lemma eval_sTop (q ℓ y : Plot) (o : Point) :
    (Calc.sTop q ℓ y).val o=sTop (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.sTop,sTop,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_sTop {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => sTop (q t) (ℓ t) (y t)) := by
  unfold sTop
  fun_prop

lemma eval_dRaw (q ℓ y m : Plot) (o : Point) :
    (Calc.dRaw q ℓ y m).val o=dRaw (q.val o) (ℓ.val o) (y.val o) (m.val o) := by
  norm_num [Calc.dRaw,dRaw,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_sBot,eval_sTop]

@[fun_prop] lemma cont_dRaw {D : Type*} [TopologicalSpace D] {q ℓ y m : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (hm : Continuous m) :
    Continuous (fun t => dRaw (q t) (ℓ t) (y t) (m t)) := by
  unfold dRaw
  fun_prop

lemma eval_nRaw (q ℓ y m : Plot) (o : Point) :
    (Calc.nRaw q ℓ y m).val o=nRaw (q.val o) (ℓ.val o) (y.val o) (m.val o) := by
  norm_num [Calc.nRaw,nRaw,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_ww,eval_sBot,eval_sTop]

@[fun_prop] lemma cont_nRaw {D : Type*} [TopologicalSpace D] {q ℓ y m : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (hm : Continuous m) :
    Continuous (fun t => nRaw (q t) (ℓ t) (y t) (m t)) := by
  unfold nRaw
  fun_prop

lemma eval_pz (q ℓ : Plot) (o : Point) :
    (Calc.pz q ℓ).val o=pz (q.val o) (ℓ.val o) := by
  norm_num [Calc.pz,pz,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_pR]

@[fun_prop] lemma cont_pz {D : Type*} [TopologicalSpace D] {q ℓ : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) :
    Continuous (fun t => pz (q t) (ℓ t)) := by
  unfold pz
  fun_prop

lemma eval_fz (q ℓ : Plot) (o : Point) :
    (Calc.fz q ℓ).val o=fz (q.val o) (ℓ.val o) := by
  norm_num [Calc.fz,fz,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_eR]

@[fun_prop] lemma cont_fz {D : Type*} [TopologicalSpace D] {q ℓ : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) :
    Continuous (fun t => fz (q t) (ℓ t)) := by
  unfold fz
  fun_prop

lemma eval_pt (q ℓ y : Plot) (o : Point) :
    (Calc.pt q ℓ y).val o=pt (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.pt,pt,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_pR,eval_ww,eval_nn]

@[fun_prop] lemma cont_pt {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => pt (q t) (ℓ t) (y t)) := by
  unfold pt
  fun_prop

lemma eval_ft (q ℓ y : Plot) (o : Point) :
    (Calc.ft q ℓ y).val o=ft (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.ft,ft,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_eR,eval_ww,eval_nn]

@[fun_prop] lemma cont_ft {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => ft (q t) (ℓ t) (y t)) := by
  unfold ft
  fun_prop

lemma eval_pm (q ℓ y : Plot) (o : Point) :
    (Calc.pm q ℓ y).val o=pm (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.pm,pm,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_pR]

@[fun_prop] lemma cont_pm {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => pm (q t) (ℓ t) (y t)) := by
  unfold pm
  fun_prop

lemma eval_fm (q ℓ y : Plot) (o : Point) :
    (Calc.fm q ℓ y).val o=fm (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.fm,fm,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_eR]

@[fun_prop] lemma cont_fm {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => fm (q t) (ℓ t) (y t)) := by
  unfold fm
  fun_prop

lemma eval_vg (q ℓ y : Plot) (o : Point) :
    (Calc.vg q ℓ y).val o=vg (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.vg,vg,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_ww,eval_nn,eval_gg,eval_ft]

@[fun_prop] lemma cont_vg {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => vg (q t) (ℓ t) (y t)) := by
  unfold vg
  fun_prop

lemma eval_wc (q ℓ y : Plot) (o : Point) :
    (Calc.wc q ℓ y).val o=wc (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.wc,wc,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_cc]

@[fun_prop] lemma cont_wc {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => wc (q t) (ℓ t) (y t)) := by
  unfold wc
  fun_prop

lemma eval_denL (q ℓ y : Plot) (o : Point) :
    (Calc.denL q ℓ y).val o=denL (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.denL,denL,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_pz,eval_pt]

@[fun_prop] lemma cont_denL {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => denL (q t) (ℓ t) (y t)) := by
  unfold denL
  fun_prop

lemma eval_denH (q ℓ y : Plot) (o : Point) :
    (Calc.denH q ℓ y).val o=denH (q.val o) (ℓ.val o) (y.val o) := by
  norm_num [Calc.denH,denH,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_pz,eval_pt,eval_fm]

@[fun_prop] lemma cont_denH {D : Type*} [TopologicalSpace D] {q ℓ y : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => denH (q t) (ℓ t) (y t)) := by
  unfold denH
  fun_prop

lemma eval_lowL (q ℓ y h : Plot) (o : Point) :
    (Calc.lowL q ℓ y h).val o=lowL (q.val o) (ℓ.val o) (y.val o) (h.val o) := by
  norm_num [Calc.lowL,lowL,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_cc,eval_pz,eval_fz,eval_pt,eval_ft,eval_vg,eval_wc,eval_denL]

@[fun_prop] lemma cont_lowL {D : Type*} [TopologicalSpace D] {q ℓ y h : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (hh : Continuous h) :
    Continuous (fun t => lowL (q t) (ℓ t) (y t) (h t)) := by
  unfold lowL
  fun_prop

lemma eval_lowH (q ℓ y h : Plot) (o : Point) :
    (Calc.lowH q ℓ y h).val o=lowH (q.val o) (ℓ.val o) (y.val o) (h.val o) := by
  norm_num [Calc.lowH,lowH,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_cc,eval_fz,eval_pt,eval_pm,eval_fm,eval_vg,eval_wc,eval_denH]

@[fun_prop] lemma cont_lowH {D : Type*} [TopologicalSpace D] {q ℓ y h : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (hh : Continuous h) :
    Continuous (fun t => lowH (q t) (ℓ t) (y t) (h t)) := by
  unfold lowH
  fun_prop

lemma eval_signL (q ℓ y h m a b : Plot) (o : Point) :
    (Calc.signL q ℓ y h m a b).val o=signL (q.val o) (ℓ.val o) (y.val o) (h.val o) (m.val o) (a.val o) (b.val o) := by
  norm_num [Calc.signL,signL,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_dRaw,eval_nRaw,eval_denL,eval_lowL]

@[fun_prop] lemma cont_signL {D : Type*} [TopologicalSpace D] {q ℓ y h m a b : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (hh : Continuous h) (hm : Continuous m) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => signL (q t) (ℓ t) (y t) (h t) (m t) (a t) (b t)) := by
  unfold signL
  fun_prop

lemma eval_signH (q ℓ y h m a b : Plot) (o : Point) :
    (Calc.signH q ℓ y h m a b).val o=signH (q.val o) (ℓ.val o) (y.val o) (h.val o) (m.val o) (a.val o) (b.val o) := by
  norm_num [Calc.signH,signH,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,eval_dRaw,eval_nRaw,eval_denH,eval_lowH]

@[fun_prop] lemma cont_signH {D : Type*} [TopologicalSpace D] {q ℓ y h m a b : D → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (hh : Continuous h) (hm : Continuous m) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => signH (q t) (ℓ t) (y t) (h t) (m t) (a t) (b t)) := by
  unfold signH
  fun_prop

lemma eval_polS (u v : Plot) (o : Point) :
    (Calc.polS u v).val o=polS (u.val o) (v.val o) := by
  norm_num [Calc.polS,polS,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_polS {D : Type*} [TopologicalSpace D] {u v : D → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => polS (u t) (v t)) := by
  unfold polS
  fun_prop

lemma eval_polA (x u v : Plot) (o : Point) :
    (Calc.polA x u v).val o=polA (x.val o) (u.val o) (v.val o) := by
  norm_num [Calc.polA,polA,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_polA {D : Type*} [TopologicalSpace D] {x u v : D → ℝ}
    (hx : Continuous x) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => polA (x t) (u t) (v t)) := by
  unfold polA
  fun_prop

lemma eval_polB (x u v : Plot) (o : Point) :
    (Calc.polB x u v).val o=polB (x.val o) (u.val o) (v.val o) := by
  norm_num [Calc.polB,polB,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_polB {D : Type*} [TopologicalSpace D] {x u v : D → ℝ}
    (hx : Continuous x) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => polB (x t) (u t) (v t)) := by
  unfold polB
  fun_prop

lemma eval_polC (u v : Plot) (o : Point) :
    (Calc.polC u v).val o=polC (u.val o) (v.val o) := by
  norm_num [Calc.polC,polC,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_polC {D : Type*} [TopologicalSpace D] {u v : D → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => polC (u t) (v t)) := by
  unfold polC
  fun_prop

lemma eval_polD (x u v : Plot) (o : Point) :
    (Calc.polD x u v).val o=polD (x.val o) (u.val o) (v.val o) := by
  norm_num [Calc.polD,polD,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_polD {D : Type*} [TopologicalSpace D] {x u v : D → ℝ}
    (hx : Continuous x) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => polD (x t) (u t) (v t)) := by
  unfold polD
  fun_prop

lemma eval_polG (u v : Plot) (o : Point) :
    (Calc.polG u v).val o=polG (u.val o) (v.val o) := by
  norm_num [Calc.polG,polG,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_polG {D : Type*} [TopologicalSpace D] {u v : D → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => polG (u t) (v t)) := by
  unfold polG
  fun_prop

lemma eval_polH (u v : Plot) (o : Point) :
    (Calc.polH u v).val o=polH (u.val o) (v.val o) := by
  norm_num [Calc.polH,polH,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]

@[fun_prop] lemma cont_polH {D : Type*} [TopologicalSpace D] {u v : D → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => polH (u t) (v t)) := by
  unfold polH
  fun_prop

end PL01.Family.PG.Transfer.Seed.Bank.Cert
