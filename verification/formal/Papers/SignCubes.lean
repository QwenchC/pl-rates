import Papers.SignEval
import Papers.SignBits
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Polys
open BoxProof Plot
set_option maxHeartbeats 3000000
structure Signs (q y t u k b : ℝ) : Prop where
  nC : 0 ≤ C q y t u
  nJq : 0 ≤ J q y t u q
  nJr : 0 ≤ J q y t u 1
  nHq : 0 ≤ H q y t u q
  nHr : 0 ≤ H q y t u 1
  nedge : 0 ≤ edge q y t u
  ntip : 0 ≤ tip q y t u
  nback : 0 ≤ back q y k b

@[fun_prop] lemma cont_K {B : Type*} [TopologicalSpace B] {q y : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) :
    Continuous (fun i => K (q i) (y i)) := by
  unfold K
  fun_prop

@[fun_prop] lemma cont_W {B : Type*} [TopologicalSpace B] {q y : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) :
    Continuous (fun i => W (q i) (y i)) := by
  unfold W
  fun_prop

@[fun_prop] lemma cont_N {B : Type*} [TopologicalSpace B] {q y t u : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun i => N (q i) (y i) (t i) (u i)) := by
  unfold N
  fun_prop

@[fun_prop] lemma cont_slope {B : Type*} [TopologicalSpace B] {q y m : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (hm : Continuous m) :
    Continuous (fun i => slope (q i) (y i) (m i)) := by
  unfold slope
  fun_prop

@[fun_prop] lemma cont_C {B : Type*} [TopologicalSpace B] {q y t u : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun i => C (q i) (y i) (t i) (u i)) := by
  unfold C
  fun_prop

@[fun_prop] lemma cont_J {B : Type*} [TopologicalSpace B] {q y t u m : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (ht : Continuous t) (hu : Continuous u) (hm : Continuous m) :
    Continuous (fun i => J (q i) (y i) (t i) (u i) (m i)) := by
  unfold J
  fun_prop

@[fun_prop] lemma cont_H {B : Type*} [TopologicalSpace B] {q y t u m : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (ht : Continuous t) (hu : Continuous u) (hm : Continuous m) :
    Continuous (fun i => H (q i) (y i) (t i) (u i) (m i)) := by
  unfold H
  fun_prop

@[fun_prop] lemma cont_base {B : Type*} [TopologicalSpace B] {q y m : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (hm : Continuous m) :
    Continuous (fun i => base (q i) (y i) (m i)) := by
  unfold base
  fun_prop

@[fun_prop] lemma cont_ratio {B : Type*} [TopologicalSpace B] {q y t u : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun i => ratio (q i) (y i) (t i) (u i)) := by
  unfold ratio
  fun_prop

@[fun_prop] lemma cont_edge {B : Type*} [TopologicalSpace B] {q y t u : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun i => edge (q i) (y i) (t i) (u i)) := by
  unfold edge
  fun_prop

@[fun_prop] lemma cont_tip {B : Type*} [TopologicalSpace B] {q y t u : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun i => tip (q i) (y i) (t i) (u i)) := by
  unfold tip
  fun_prop

@[fun_prop] lemma cont_back {B : Type*} [TopologicalSpace B] {q y k b : B → ℝ}
    (hq : Continuous q) (hy : Continuous y) (hk : Continuous k) (hb : Continuous b) :
    Continuous (fun i => back (q i) (y i) (k i) (b i)) := by
  unfold back
  fun_prop

variable {x d r : ℝ}

theorem boxAn (hx : x∈Icc (0:ℝ) 1) (hd : d∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) :
    Signs (7/8*x) (-r) (1-1/4*d) 1 (7*(7/8*x)) 5 := by
  constructor
  · apply closed Check.AnC_ok (F:=fun x d r => C (7/8*x) (-r) (1-1/4*d) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.AnC,eval_C,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.AnJq_ok (F:=fun x d r => J (7/8*x) (-r) (1-1/4*d) 1 (7/8*x)) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.AnJq,eval_J,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.AnJr_ok (F:=fun x d r => J (7/8*x) (-r) (1-1/4*d) 1 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.AnJr,eval_J,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.AnHq_ok (F:=fun x d r => H (7/8*x) (-r) (1-1/4*d) 1 (7/8*x)) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.AnHq,eval_H,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.AnHr_ok (F:=fun x d r => H (7/8*x) (-r) (1-1/4*d) 1 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.AnHr,eval_H,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.Anedge_ok (F:=fun x d r => edge (7/8*x) (-r) (1-1/4*d) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Anedge,eval_edge,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.Antip_ok (F:=fun x d r => tip (7/8*x) (-r) (1-1/4*d) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Antip,eval_tip,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.Anback_ok (F:=fun x _ r => back (7/8*x) (-r) (7*(7/8*x)) 5) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Anback,eval_back,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.zval,Plot.neg]

theorem boxAp (hx : x∈Icc (0:ℝ) 1) (hd : d∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) :
    Signs (7/8*x) r (1-1/4*d) 1 (7*(7/8*x)) 3 := by
  constructor
  · apply closed Check.ApC_ok (F:=fun x d r => C (7/8*x) r (1-1/4*d) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.ApC,eval_C,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.ApJq_ok (F:=fun x d r => J (7/8*x) r (1-1/4*d) 1 (7/8*x)) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.ApJq,eval_J,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.ApJr_ok (F:=fun x d r => J (7/8*x) r (1-1/4*d) 1 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.ApJr,eval_J,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.ApHq_ok (F:=fun x d r => H (7/8*x) r (1-1/4*d) 1 (7/8*x)) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.ApHq,eval_H,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.ApHr_ok (F:=fun x d r => H (7/8*x) r (1-1/4*d) 1 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.ApHr,eval_H,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.Apedge_ok (F:=fun x d r => edge (7/8*x) r (1-1/4*d) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Apedge,eval_edge,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.Aptip_ok (F:=fun x d r => tip (7/8*x) r (1-1/4*d) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Aptip,eval_tip,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.Apback_ok (F:=fun x _ r => back (7/8*x) r (7*(7/8*x)) 3) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Apback,eval_back,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.zval]

theorem boxBn (hx : x∈Icc (0:ℝ) 1) (hd : d∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) :
    Signs (7/8+1/8*x) (-r) (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) (15*(7/8+1/8*x)-7) 5 := by
  constructor
  · apply closed Check.BnC_ok (F:=fun x d r => C (7/8+1/8*x) (-r) (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x))) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BnC,eval_C,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.BnJq_ok (F:=fun x d r => J (7/8+1/8*x) (-r) (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) (7/8+1/8*x)) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BnJq,eval_J,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.BnJr_ok (F:=fun x d r => J (7/8+1/8*x) (-r) (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BnJr,eval_J,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.BnHq_ok (F:=fun x d r => H (7/8+1/8*x) (-r) (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) (7/8+1/8*x)) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BnHq,eval_H,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.BnHr_ok (F:=fun x d r => H (7/8+1/8*x) (-r) (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BnHr,eval_H,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.Bnedge_ok (F:=fun x d r => edge (7/8+1/8*x) (-r) (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x))) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Bnedge,eval_edge,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.Bntip_ok (F:=fun x d r => tip (7/8+1/8*x) (-r) (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x))) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Bntip,eval_tip,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval,Plot.neg]
  · apply closed Check.Bnback_ok (F:=fun x _ r => back (7/8+1/8*x) (-r) (15*(7/8+1/8*x)-7) 5) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Bnback,eval_back,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.zval,Plot.neg]

theorem boxBp (hx : x∈Icc (0:ℝ) 1) (hd : d∈Icc (0:ℝ) 1) (hr : r∈Icc (0:ℝ) 1) :
    Signs (7/8+1/8*x) r (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) (15*(7/8+1/8*x)-7) 3 := by
  constructor
  · apply closed Check.BpC_ok (F:=fun x d r => C (7/8+1/8*x) r (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x))) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BpC,eval_C,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.BpJq_ok (F:=fun x d r => J (7/8+1/8*x) r (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) (7/8+1/8*x)) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BpJq,eval_J,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.BpJr_ok (F:=fun x d r => J (7/8+1/8*x) r (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BpJr,eval_J,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.BpHq_ok (F:=fun x d r => H (7/8+1/8*x) r (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) (7/8+1/8*x)) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BpHq,eval_H,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.BpHr_ok (F:=fun x d r => H (7/8+1/8*x) r (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x)) 1) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.BpHr,eval_H,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.Bpedge_ok (F:=fun x d r => edge (7/8+1/8*x) r (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x))) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Bpedge,eval_edge,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.Bptip_ok (F:=fun x d r => tip (7/8+1/8*x) r (4*(7/8+1/8*x)-7*d*(1-(7/8+1/8*x))) (4*(7/8+1/8*x))) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Bptip,eval_tip,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.yval,Plot.zval]
  · apply closed Check.Bpback_ok (F:=fun x _ r => back (7/8+1/8*x) r (15*(7/8+1/8*x)-7) 3) _ hx hd hr
    · fun_prop
    intro x d r
    norm_num [Check.Bpback,eval_back,Plot.plus,Plot.minus,Plot.times,Plot.numeral,Plot.fraction,Plot.xval,Plot.zval]
end PL01.Family.PG.Polys
