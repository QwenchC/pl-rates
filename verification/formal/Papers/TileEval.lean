import Papers.TilePolys
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Tile
open BoxProof Plot
set_option maxHeartbeats 1200000

lemma val_quota (ℓ u : Plot) (p : Point) :
    (Calc.quota ℓ u).val p=quota (ℓ.val p) (u.val p) := by
  norm_num [Calc.quota,quota,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_quota {B : Type*} [TopologicalSpace B] {ℓ u : B → ℝ}
    (hℓ : Continuous ℓ) (hu : Continuous u) :
    Continuous (fun t => quota (ℓ t) (u t)) := by
  unfold quota
  fun_prop

lemma val_bias (q ℓ u : Plot) (p : Point) :
    (Calc.bias q ℓ u).val p=bias (q.val p) (ℓ.val p) (u.val p) := by
  norm_num [Calc.bias,bias,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_bias {B : Type*} [TopologicalSpace B] {q ℓ u : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hu : Continuous u) :
    Continuous (fun t => bias (q t) (ℓ t) (u t)) := by
  unfold bias
  fun_prop

lemma val_shape (m : Plot) (p : Point) :
    (Calc.shape m).val p=shape (m.val p) := by
  norm_num [Calc.shape,shape,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_shape {B : Type*} [TopologicalSpace B] {m : B → ℝ}
    (hm : Continuous m) :
    Continuous (fun t => shape (m t)) := by
  unfold shape
  fun_prop

lemma val_lead (q ℓ : Plot) (p : Point) :
    (Calc.lead q ℓ).val p=lead (q.val p) (ℓ.val p) := by
  norm_num [Calc.lead,lead,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_shape]

@[fun_prop] lemma cont_lead {B : Type*} [TopologicalSpace B] {q ℓ : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) :
    Continuous (fun t => lead (q t) (ℓ t)) := by
  unfold lead
  fun_prop

lemma val_trail (q ℓ : Plot) (p : Point) :
    (Calc.trail q ℓ).val p=trail (q.val p) (ℓ.val p) := by
  norm_num [Calc.trail,trail,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_shape]

@[fun_prop] lemma cont_trail {B : Type*} [TopologicalSpace B] {q ℓ : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) :
    Continuous (fun t => trail (q t) (ℓ t)) := by
  unfold trail
  fun_prop

lemma val_obstruct (q ℓ : Plot) (p : Point) :
    (Calc.obstruct q ℓ).val p=obstruct (q.val p) (ℓ.val p) := by
  norm_num [Calc.obstruct,obstruct,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_lead,val_trail]

@[fun_prop] lemma cont_obstruct {B : Type*} [TopologicalSpace B] {q ℓ : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) :
    Continuous (fun t => obstruct (q t) (ℓ t)) := by
  unfold obstruct
  fun_prop

lemma val_front (q y : Plot) (p : Point) :
    (Calc.front q y).val p=front (q.val p) (y.val p) := by
  norm_num [Calc.front,front,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_front {B : Type*} [TopologicalSpace B] {q y : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) :
    Continuous (fun t => front (q t) (y t)) := by
  unfold front
  fun_prop

lemma val_rear (q y h : Plot) (p : Point) :
    (Calc.rear q y h).val p=rear (q.val p) (y.val p) (h.val p) := by
  norm_num [Calc.rear,rear,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_rear {B : Type*} [TopologicalSpace B] {q y h : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (hh : Continuous h) :
    Continuous (fun t => rear (q t) (y t) (h t)) := by
  unfold rear
  fun_prop

lemma val_speed (q y h : Plot) (p : Point) :
    (Calc.speed q y h).val p=speed (q.val p) (y.val p) (h.val p) := by
  norm_num [Calc.speed,speed,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_speed {B : Type*} [TopologicalSpace B] {q y h : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (hh : Continuous h) :
    Continuous (fun t => speed (q t) (y t) (h t)) := by
  unfold speed
  fun_prop

lemma val_rise (y a : Plot) (p : Point) :
    (Calc.rise y a).val p=rise (y.val p) (a.val p) := by
  norm_num [Calc.rise,rise,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_rise {B : Type*} [TopologicalSpace B] {y a : B → ℝ}
    (hy : Continuous y) (ha : Continuous a) :
    Continuous (fun t => rise (y t) (a t)) := by
  unfold rise
  fun_prop

lemma val_slide (q y a : Plot) (p : Point) :
    (Calc.slide q y a).val p=slide (q.val p) (y.val p) (a.val p) := by
  norm_num [Calc.slide,slide,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_slide {B : Type*} [TopologicalSpace B] {q y a : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (ha : Continuous a) :
    Continuous (fun t => slide (q t) (y t) (a t)) := by
  unfold slide
  fun_prop

lemma val_omega (q ℓ u y a d : Plot) (p : Point) :
    (Calc.omega q ℓ u y a d).val p=omega (q.val p) (ℓ.val p) (u.val p) (y.val p) (a.val p) (d.val p) := by
  norm_num [Calc.omega,omega,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_omega {B : Type*} [TopologicalSpace B] {q ℓ u y a d : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hu : Continuous u) (hy : Continuous y) (ha : Continuous a) (hd : Continuous d) :
    Continuous (fun t => omega (q t) (ℓ t) (u t) (y t) (a t) (d t)) := by
  unfold omega
  fun_prop

lemma val_disc (q ℓ x y a d : Plot) (p : Point) :
    (Calc.disc q ℓ x y a d).val p=disc (q.val p) (ℓ.val p) (x.val p) (y.val p) (a.val p) (d.val p) := by
  norm_num [Calc.disc,disc,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_rise,val_slide]

@[fun_prop] lemma cont_disc {B : Type*} [TopologicalSpace B] {q ℓ x y a d : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hx : Continuous x) (hy : Continuous y) (ha : Continuous a) (hd : Continuous d) :
    Continuous (fun t => disc (q t) (ℓ t) (x t) (y t) (a t) (d t)) := by
  unfold disc
  fun_prop

lemma val_floorV (ℓ u : Plot) (p : Point) :
    (Calc.floorV ℓ u).val p=floorV (ℓ.val p) (u.val p) := by
  norm_num [Calc.floorV,floorV,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]
  ring

@[fun_prop] lemma cont_floorV {B : Type*} [TopologicalSpace B] {ℓ u : B → ℝ}
    (hℓ : Continuous ℓ) (hu : Continuous u) :
    Continuous (fun t => floorV (ℓ t) (u t)) := by
  unfold floorV
  fun_prop

lemma val_part (q ℓ y a m : Plot) (p : Point) :
    (Calc.part q ℓ y a m).val p=part (q.val p) (ℓ.val p) (y.val p) (a.val p) (m.val p) := by
  norm_num [Calc.part,part,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_rise,val_slide]

@[fun_prop] lemma cont_part {B : Type*} [TopologicalSpace B] {q ℓ y a m : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (ha : Continuous a) (hm : Continuous m) :
    Continuous (fun t => part (q t) (ℓ t) (y t) (a t) (m t)) := by
  unfold part
  fun_prop

lemma val_bright (q ℓ u y a m : Plot) (p : Point) :
    (Calc.bright q ℓ u y a m).val p=bright (q.val p) (ℓ.val p) (u.val p) (y.val p) (a.val p) (m.val p) := by
  norm_num [Calc.bright,bright,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_rise,val_slide,val_floorV,val_part]

@[fun_prop] lemma cont_bright {B : Type*} [TopologicalSpace B] {q ℓ u y a m : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hu : Continuous u) (hy : Continuous y) (ha : Continuous a) (hm : Continuous m) :
    Continuous (fun t => bright (q t) (ℓ t) (u t) (y t) (a t) (m t)) := by
  unfold bright
  fun_prop

lemma val_dark (q ℓ u y a d m : Plot) (p : Point) :
    (Calc.dark q ℓ u y a d m).val p=dark (q.val p) (ℓ.val p) (u.val p) (y.val p) (a.val p) (d.val p) (m.val p) := by
  norm_num [Calc.dark,dark,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_omega,val_part]

@[fun_prop] lemma cont_dark {B : Type*} [TopologicalSpace B] {q ℓ u y a d m : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hu : Continuous u) (hy : Continuous y) (ha : Continuous a) (hd : Continuous d) (hm : Continuous m) :
    Continuous (fun t => dark (q t) (ℓ t) (u t) (y t) (a t) (d t) (m t)) := by
  unfold dark
  fun_prop

lemma val_darkA (q ℓ u y a d m : Plot) (p : Point) :
    (Calc.darkA q ℓ u y a d m).val p=darkA (q.val p) (ℓ.val p) (u.val p) (y.val p) (a.val p) (d.val p) (m.val p) := by
  norm_num [Calc.darkA,darkA,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_slide,val_floorV,val_dark]

@[fun_prop] lemma cont_darkA {B : Type*} [TopologicalSpace B] {q ℓ u y a d m : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hu : Continuous u) (hy : Continuous y) (ha : Continuous a) (hd : Continuous d) (hm : Continuous m) :
    Continuous (fun t => darkA (q t) (ℓ t) (u t) (y t) (a t) (d t) (m t)) := by
  unfold darkA
  fun_prop

lemma val_darkB (q ℓ u y a d m : Plot) (p : Point) :
    (Calc.darkB q ℓ u y a d m).val p=darkB (q.val p) (ℓ.val p) (u.val p) (y.val p) (a.val p) (d.val p) (m.val p) := by
  norm_num [Calc.darkB,darkB,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_slide,val_floorV,val_dark]

@[fun_prop] lemma cont_darkB {B : Type*} [TopologicalSpace B] {q ℓ u y a d m : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hu : Continuous u) (hy : Continuous y) (ha : Continuous a) (hd : Continuous d) (hm : Continuous m) :
    Continuous (fun t => darkB (q t) (ℓ t) (u t) (y t) (a t) (d t) (m t)) := by
  unfold darkB
  fun_prop

lemma val_major (q ℓ y : Plot) (p : Point) :
    (Calc.major q ℓ y).val p=major (q.val p) (ℓ.val p) (y.val p) := by
  norm_num [Calc.major,major,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction]

@[fun_prop] lemma cont_major {B : Type*} [TopologicalSpace B] {q ℓ y : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) :
    Continuous (fun t => major (q t) (ℓ t) (y t)) := by
  unfold major
  fun_prop

lemma val_short (q ℓ y a g : Plot) (p : Point) :
    (Calc.short q ℓ y a g).val p=short (q.val p) (ℓ.val p) (y.val p) (a.val p) (g.val p) := by
  norm_num [Calc.short,short,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_major]

@[fun_prop] lemma cont_short {B : Type*} [TopologicalSpace B] {q ℓ y a g : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (ha : Continuous a) (hg : Continuous g) :
    Continuous (fun t => short (q t) (ℓ t) (y t) (a t) (g t)) := by
  unfold short
  fun_prop

lemma val_long (q ℓ y a g : Plot) (p : Point) :
    (Calc.long q ℓ y a g).val p=long (q.val p) (ℓ.val p) (y.val p) (a.val p) (g.val p) := by
  norm_num [Calc.long,long,Plot.plus,Plot.minus,Plot.times,Plot.pow,Plot.numeral,Plot.fraction,val_major]

@[fun_prop] lemma cont_long {B : Type*} [TopologicalSpace B] {q ℓ y a g : B → ℝ}
    (hq : Continuous q) (hℓ : Continuous ℓ) (hy : Continuous y) (ha : Continuous a) (hg : Continuous g) :
    Continuous (fun t => long (q t) (ℓ t) (y t) (a t) (g t)) := by
  unfold long
  fun_prop

end PL01.Family.PG.Transfer.Seed.Mirror.Tile
