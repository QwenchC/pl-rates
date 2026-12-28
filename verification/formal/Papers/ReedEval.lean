import Papers.ReedForms
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
open BoxProof Plot
set_option maxHeartbeats 1200000

lemma val_core (q l x m u : Plot) (pnt : Point) :
    (Calc.core q l x m u).val pnt=core (q.val pnt) (l.val pnt) (x.val pnt) (m.val pnt) (u.val pnt) := by
  norm_num [Calc.core,core,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_core {B : Type*} [TopologicalSpace B] {q l x m u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (hm : Continuous m) (hu : Continuous u) :
    Continuous (fun t' => core (q t') (l t') (x t') (m t') (u t')) := by
  unfold core
  fun_prop

lemma val_left (q l x a b m u : Plot) (pnt : Point) :
    (Calc.left q l x a b m u).val pnt=left (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (m.val pnt) (u.val pnt) := by
  norm_num [Calc.left,left,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_left {B : Type*} [TopologicalSpace B] {q l x a b m u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) (hu : Continuous u) :
    Continuous (fun t' => left (q t') (l t') (x t') (a t') (b t') (m t') (u t')) := by
  unfold left
  fun_prop

lemma val_cross (q l x a b m u : Plot) (pnt : Point) :
    (Calc.cross q l x a b m u).val pnt=cross (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (m.val pnt) (u.val pnt) := by
  norm_num [Calc.cross,cross,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cross {B : Type*} [TopologicalSpace B] {q l x a b m u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) (hu : Continuous u) :
    Continuous (fun t' => cross (q t') (l t') (x t') (a t') (b t') (m t') (u t')) := by
  unfold cross
  fun_prop

lemma val_right (q l x a b m : Plot) (pnt : Point) :
    (Calc.right q l x a b m).val pnt=right (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (m.val pnt) := by
  norm_num [Calc.right,right,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_right {B : Type*} [TopologicalSpace B] {q l x a b m : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) :
    Continuous (fun t' => right (q t') (l t') (x t') (a t') (b t') (m t')) := by
  unfold right
  fun_prop

lemma val_polar (q l x a b m u j k r t : Plot) (pnt : Point) :
    (Calc.polar q l x a b m u j k r t).val pnt=polar (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (m.val pnt) (u.val pnt) (j.val pnt) (k.val pnt) (r.val pnt) (t.val pnt) := by
  norm_num [Calc.polar,polar,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_core,val_left,val_cross,val_right]

@[fun_prop] lemma cont_polar {B : Type*} [TopologicalSpace B] {q l x a b m u j k r t : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) (hu : Continuous u) (hj : Continuous j) (hk : Continuous k) (hr : Continuous r) (ht : Continuous t) :
    Continuous (fun t' => polar (q t') (l t') (x t') (a t') (b t') (m t') (u t') (j t') (k t') (r t') (t t')) := by
  unfold polar
  fun_prop

lemma val_bl (q l x : Plot) (pnt : Point) :
    (Calc.bl q l x).val pnt=bl (q.val pnt) (l.val pnt) (x.val pnt) := by
  norm_num [Calc.bl,bl,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_bl {B : Type*} [TopologicalSpace B] {q l x : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) :
    Continuous (fun t' => bl (q t') (l t') (x t')) := by
  unfold bl
  fun_prop

lemma val_LL (q l x a b m u : Plot) (pnt : Point) :
    (Calc.LL q l x a b m u).val pnt=LL (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (m.val pnt) (u.val pnt) := by
  norm_num [Calc.LL,LL,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_polar,val_bl]

@[fun_prop] lemma cont_LL {B : Type*} [TopologicalSpace B] {q l x a b m u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) (hu : Continuous u) :
    Continuous (fun t' => LL (q t') (l t') (x t') (a t') (b t') (m t') (u t')) := by
  unfold LL
  fun_prop

lemma val_LR (q l x a b m u : Plot) (pnt : Point) :
    (Calc.LR q l x a b m u).val pnt=LR (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (m.val pnt) (u.val pnt) := by
  norm_num [Calc.LR,LR,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_polar,val_bl]

@[fun_prop] lemma cont_LR {B : Type*} [TopologicalSpace B] {q l x a b m u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) (hu : Continuous u) :
    Continuous (fun t' => LR (q t') (l t') (x t') (a t') (b t') (m t') (u t')) := by
  unfold LR
  fun_prop

lemma val_RR (q l x a b m u : Plot) (pnt : Point) :
    (Calc.RR q l x a b m u).val pnt=RR (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (m.val pnt) (u.val pnt) := by
  norm_num [Calc.RR,RR,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_polar]

@[fun_prop] lemma cont_RR {B : Type*} [TopologicalSpace B] {q l x a b m u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hm : Continuous m) (hu : Continuous u) :
    Continuous (fun t' => RR (q t') (l t') (x t') (a t') (b t') (m t') (u t')) := by
  unfold RR
  fun_prop

lemma val_energy (q l p x a ax b bx : Plot) (pnt : Point) :
    (Calc.energy q l p x a ax b bx).val pnt=energy (q.val pnt) (l.val pnt) (p.val pnt) (x.val pnt) (a.val pnt) (ax.val pnt) (b.val pnt) (bx.val pnt) := by
  norm_num [Calc.energy,energy,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_energy {B : Type*} [TopologicalSpace B] {q l p x a ax b bx : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hp : Continuous p) (hx : Continuous x) (ha : Continuous a) (hax : Continuous ax) (hb : Continuous b) (hbx : Continuous bx) :
    Continuous (fun t' => energy (q t') (l t') (p t') (x t') (a t') (ax t') (b t') (bx t')) := by
  unfold energy
  fun_prop

lemma val_guard (q l x h : Plot) (pnt : Point) :
    (Calc.guard q l x h).val pnt=guard (q.val pnt) (l.val pnt) (x.val pnt) (h.val pnt) := by
  norm_num [Calc.guard,guard,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_guard {B : Type*} [TopologicalSpace B] {q l x h : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (hh : Continuous h) :
    Continuous (fun t' => guard (q t') (l t') (x t') (h t')) := by
  unfold guard
  fun_prop

lemma val_flat (q x h : Plot) (pnt : Point) :
    (Calc.flat q x h).val pnt=flat (q.val pnt) (x.val pnt) (h.val pnt) := by
  norm_num [Calc.flat,flat,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_flat {B : Type*} [TopologicalSpace B] {q x h : B → ℝ}
    (hq : Continuous q) (hx : Continuous x) (hh : Continuous h) :
    Continuous (fun t' => flat (q t') (x t') (h t')) := by
  unfold flat
  fun_prop

lemma val_df (q x h : Plot) (pnt : Point) :
    (Calc.df q x h).val pnt=df (q.val pnt) (x.val pnt) (h.val pnt) := by
  norm_num [Calc.df,df,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_df {B : Type*} [TopologicalSpace B] {q x h : B → ℝ}
    (hq : Continuous q) (hx : Continuous x) (hh : Continuous h) :
    Continuous (fun t' => df (q t') (x t') (h t')) := by
  unfold df
  fun_prop

lemma val_rn (q l u : Plot) (pnt : Point) :
    (Calc.rn q l u).val pnt=rn (q.val pnt) (l.val pnt) (u.val pnt) := by
  norm_num [Calc.rn,rn,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_rn {B : Type*} [TopologicalSpace B] {q l u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hu : Continuous u) :
    Continuous (fun t' => rn (q t') (l t') (u t')) := by
  unfold rn
  fun_prop

lemma val_term (q l u : Plot) (pnt : Point) :
    (Calc.term q l u).val pnt=term (q.val pnt) (l.val pnt) (u.val pnt) := by
  norm_num [Calc.term,term,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_rn]

@[fun_prop] lemma cont_term {B : Type*} [TopologicalSpace B] {q l u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hu : Continuous u) :
    Continuous (fun t' => term (q t') (l t') (u t')) := by
  unfold term
  fun_prop

lemma val_bottom (q l u : Plot) (pnt : Point) :
    (Calc.bottom q l u).val pnt=bottom (q.val pnt) (l.val pnt) (u.val pnt) := by
  norm_num [Calc.bottom,bottom,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_rn,val_term]

@[fun_prop] lemma cont_bottom {B : Type*} [TopologicalSpace B] {q l u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hu : Continuous u) :
    Continuous (fun t' => bottom (q t') (l t') (u t')) := by
  unfold bottom
  fun_prop

lemma val_top (q l u : Plot) (pnt : Point) :
    (Calc.top q l u).val pnt=top (q.val pnt) (l.val pnt) (u.val pnt) := by
  norm_num [Calc.top,top,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_rn,val_term]

@[fun_prop] lemma cont_top {B : Type*} [TopologicalSpace B] {q l u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hu : Continuous u) :
    Continuous (fun t' => top (q t') (l t') (u t')) := by
  unfold top
  fun_prop

lemma val_inlet (q l x a b u : Plot) (pnt : Point) :
    (Calc.inlet q l x a b u).val pnt=inlet (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (u.val pnt) := by
  norm_num [Calc.inlet,inlet,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_core,val_bottom,val_top]

@[fun_prop] lemma cont_inlet {B : Type*} [TopologicalSpace B] {q l x a b u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) :
    Continuous (fun t' => inlet (q t') (l t') (x t') (a t') (b t') (u t')) := by
  unfold inlet
  fun_prop

lemma val_outlet (q l x a b u : Plot) (pnt : Point) :
    (Calc.outlet q l x a b u).val pnt=outlet (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (u.val pnt) := by
  norm_num [Calc.outlet,outlet,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_core,val_bottom]

@[fun_prop] lemma cont_outlet {B : Type*} [TopologicalSpace B] {q l x a b u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) :
    Continuous (fun t' => outlet (q t') (l t') (x t') (a t') (b t') (u t')) := by
  unfold outlet
  fun_prop

lemma val_tip (q l x a b u : Plot) (pnt : Point) :
    (Calc.tip q l x a b u).val pnt=tip (q.val pnt) (l.val pnt) (x.val pnt) (a.val pnt) (b.val pnt) (u.val pnt) := by
  norm_num [Calc.tip,tip,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_inlet,val_outlet]

@[fun_prop] lemma cont_tip {B : Type*} [TopologicalSpace B] {q l x a b u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hx : Continuous x) (ha : Continuous a) (hb : Continuous b) (hu : Continuous u) :
    Continuous (fun t' => tip (q t') (l t') (x t') (a t') (b t') (u t')) := by
  unfold tip
  fun_prop

lemma val_flow (q l p x a ax b bx u : Plot) (pnt : Point) :
    (Calc.flow q l p x a ax b bx u).val pnt=flow (q.val pnt) (l.val pnt) (p.val pnt) (x.val pnt) (a.val pnt) (ax.val pnt) (b.val pnt) (bx.val pnt) (u.val pnt) := by
  norm_num [Calc.flow,flow,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_energy,val_inlet,val_outlet,val_tip]

@[fun_prop] lemma cont_flow {B : Type*} [TopologicalSpace B] {q l p x a ax b bx u : B → ℝ}
    (hq : Continuous q) (hl : Continuous l) (hp : Continuous p) (hx : Continuous x) (ha : Continuous a) (hax : Continuous ax) (hb : Continuous b) (hbx : Continuous bx) (hu : Continuous u) :
    Continuous (fun t' => flow (q t') (l t') (p t') (x t') (a t') (ax t') (b t') (bx t') (u t')) := by
  unfold flow
  fun_prop

lemma val_limit (q p : Plot) (pnt : Point) :
    (Calc.limit q p).val pnt=limit (q.val pnt) (p.val pnt) := by
  norm_num [Calc.limit,limit,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_limit {B : Type*} [TopologicalSpace B] {q p : B → ℝ}
    (hq : Continuous q) (hp : Continuous p) :
    Continuous (fun t' => limit (q t') (p t')) := by
  unfold limit
  fun_prop

lemma val_start (q a b : Plot) (pnt : Point) :
    (Calc.start q a b).val pnt=start (q.val pnt) (a.val pnt) (b.val pnt) := by
  norm_num [Calc.start,start,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_start {B : Type*} [TopologicalSpace B] {q a b : B → ℝ}
    (hq : Continuous q) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t' => start (q t') (a t') (b t')) := by
  unfold start
  fun_prop

lemma val_roof (q x f : Plot) (pnt : Point) :
    (Calc.roof q x f).val pnt=roof (q.val pnt) (x.val pnt) (f.val pnt) := by
  norm_num [Calc.roof,roof,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_roof {B : Type*} [TopologicalSpace B] {q x f : B → ℝ}
    (hq : Continuous q) (hx : Continuous x) (hf : Continuous f) :
    Continuous (fun t' => roof (q t') (x t') (f t')) := by
  unfold roof
  fun_prop

lemma val_slope (q x f : Plot) (pnt : Point) :
    (Calc.slope q x f).val pnt=slope (q.val pnt) (x.val pnt) (f.val pnt) := by
  norm_num [Calc.slope,slope,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_slope {B : Type*} [TopologicalSpace B] {q x f : B → ℝ}
    (hq : Continuous q) (hx : Continuous x) (hf : Continuous f) :
    Continuous (fun t' => slope (q t') (x t') (f t')) := by
  unfold slope
  fun_prop

lemma val_cub (v w y z x : Plot) (pnt : Point) :
    (Calc.cub v w y z x).val pnt=cub (v.val pnt) (w.val pnt) (y.val pnt) (z.val pnt) (x.val pnt) := by
  norm_num [Calc.cub,cub,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_cub {B : Type*} [TopologicalSpace B] {v w y z x : B → ℝ}
    (hv : Continuous v) (hw : Continuous w) (hy : Continuous y) (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun t' => cub (v t') (w t') (y t') (z t') (x t')) := by
  unfold cub
  fun_prop

lemma val_grad (w y z x : Plot) (pnt : Point) :
    (Calc.grad w y z x).val pnt=grad (w.val pnt) (y.val pnt) (z.val pnt) (x.val pnt) := by
  norm_num [Calc.grad,grad,Plot.plus,Plot.minus,Plot.neg,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_grad {B : Type*} [TopologicalSpace B] {w y z x : B → ℝ}
    (hw : Continuous w) (hy : Continuous y) (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun t' => grad (w t') (y t') (z t') (x t')) := by
  unfold grad
  fun_prop

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
