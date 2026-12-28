import Family.Earliest
/-! Gluing a sequence of compact segments by the order of their supporting
linear forms. No differentiability assumption at the limiting endpoint. -/
open Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Forward (V : Set E) (q : E) := ∀ T ∈ V, 0 ≤ ⟪q,T⟫
def Aligned (κ : Param) (V : Set E) (u v : E × ℝ) : Prop :=
  (∀ T ∈ V, Chord κ T u v) ∧ (∀ q : E, Forward V q → 0 ≤ ⟪q,v.1-u.1⟫)

lemma Aligned.trans {κ : Param} {V : Set E} {x y z : E × ℝ} (ha : 0 < κ.a)
    (h : Aligned κ V x y) (g : Aligned κ V y z) : Aligned κ V x z := by
  refine ⟨fun T ht => Chord.trans ha (h.1 T ht) (g.1 T ht),?_⟩
  intro q hq
  rw [show z.1-x.1=z.1-y.1+(y.1-x.1) by abel,inner_add_right]
  exact add_nonneg (g.2 q hq) (h.2 q hq)

lemma aligned_refl (κ : Param) (V : Set E) (x : E × ℝ) : Aligned κ V x x :=
  ⟨fun _ _ => chord_refl ..,fun _ _ => by simp⟩

lemma chord_closed {κ : Param} {T : E} {f g : E × ℝ → E × ℝ}
    (hf : Continuous f) (hg : Continuous g) : IsClosed {x | Chord κ T (f x) (g x)} :=
  (isClosed_le (by fun_prop : Continuous (fun x => κ.a*‖(g x).1-(f x).1‖))
    (by fun_prop : Continuous (fun x => (f x).2-(g x).2))).inter
  (isClosed_le (by fun_prop : Continuous (fun x => cone κ*((f x).2-(g x).2)))
    (by fun_prop : Continuous (fun x => κ.a*⟪T,(g x).1-(f x).1⟫)))

lemma Chord.ordered {κ : Param} {T : E} {u v : E × ℝ} (ha : 0 < κ.a)
    (h : Chord κ T u v ∨ Chord κ T v u) (hord : v.2 ≤ u.2) : Chord κ T u v := by
  rcases h with h|h
  · exact h
  have hz := nonpos_of_mul_nonpos_right (h.1.trans (sub_nonpos.mpr hord)) ha
  have he := sub_eq_zero.mp (norm_le_zero_iff.mp hz)
  have he' := sub_nonneg.mp ((mul_nonneg ha.le (norm_nonneg _)).trans h.1)
  have : u=v := Prod.ext he (le_antisymm he' hord)
  subst v
  exact h

lemma score_swap {κ : Param} {p q : E} {u v : E × ℝ}
    (hd : 0 ≤ ⟪q-p,v.1-u.1⟫) :
    score κ q v - score κ q u ≤ score κ p v - score κ p u := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right] at hd
  unfold score
  linarith only [hd]

structure Segments (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (κ : Param) (r : ℝ) where
  pos : 0 < κ.a
  ratio : 0 < r
  ratio' : r < 1
  V : Set E
  unit : ∃ T ∈ V, ‖T‖ = 1
  data : ℕ → E × ℝ
  q : ℕ → E
  block : ℕ → Set (E × ℝ)
  scale : ∀ n, (data n).2 = r^n
  compact : ∀ n, IsCompact (block n)
  left : ∀ n, data n ∈ block n
  right : ∀ n, data (n+1) ∈ block n
  interval : ∀ n u, u ∈ block n → u.2 ∈ Icc (r^(n+1)) (r^n)
  align : ∀ n u, u ∈ block n → ∀ v ∈ block n, v.2 ≤ u.2 → Aligned κ V u v
  tangent : ∀ n u, u ∈ block n → r^(n+1) < u.2 → ∀ q : E, IsMinOn (score κ q) (block n) u →
    ∃ T ∈ V, ‖T‖=1 ∧ ⟪q-κ.m • u.1,T⟫ ≤ -u.2
  forward : ∀ n, Forward V (q (n+1)-q n)
  start : ∀ n u, u ∈ block n → score κ (q n) (data n) ≤ score κ (q n) u
  finish : ∀ n u, u ∈ block n → score κ (q (n+1)) (data (n+1)) ≤ score κ (q (n+1)) u

namespace Segments
variable {κ : Param} {r : ℝ} (C : Segments E κ r)
def raw := ⋃ n, C.block n
def K := closure C.raw

lemma vertex (n : ℕ) : C.data n ∈ C.K := subset_closure (mem_iUnion.mpr ⟨n,C.left n⟩)
lemma around {i : ℕ} {u : E × ℝ} (hu : u ∈ C.block i) :
    Aligned κ C.V (C.data i) u ∧ Aligned κ C.V u (C.data (i+1)) := by
  have h := C.interval _ _ hu
  exact ⟨C.align _ _ (C.left i) _ hu (by rw [C.scale];exact h.2),
    C.align _ _ hu _ (C.right i) (by rw [C.scale];exact h.1)⟩

lemma span {i j : ℕ} (h : i ≤ j) : Aligned κ C.V (C.data i) (C.data j) := by
  induction j,h using Nat.le_induction with
  | base => exact aligned_refl ..
  | succ j _ ih => exact Aligned.trans C.pos ih (C.around (C.right j)).1

lemma aligned_between {i j : ℕ} {u v : E × ℝ} (hi : u ∈ C.block i)
    (hj : v ∈ C.block j) (h : i < j) : Aligned κ C.V u v :=
  Aligned.trans C.pos (C.around hi).2
    (Aligned.trans C.pos (C.span (Nat.succ_le_of_lt h)) (C.around hj).1)

lemma raw_order {T : E} (ht : T ∈ C.V) {u v : E × ℝ} (hu : u ∈ C.raw) (hv : v ∈ C.raw) :
    Chord κ T u v ∨ Chord κ T v u := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  obtain ⟨j,hj⟩ := mem_iUnion.mp hv
  rcases lt_trichotomy i j with h|h|h
  · exact Or.inl ((C.aligned_between hi hj h).1 T ht)
  · subst j
    rcases le_total v.2 u.2 with h|h
    · exact Or.inl ((C.align i u hi v hj h).1 T ht)
    · exact Or.inr ((C.align i v hj u hi h).1 T ht)
  · exact Or.inr ((C.aligned_between hj hi h).1 T ht)

lemma chord {T : E} (ht : T ∈ C.V) {u v : E × ℝ} (hu : u ∈ C.K) (hv : v ∈ C.K)
    (hle : v.2 ≤ u.2) : Chord κ T u v := by
  have hclosed (x : E × ℝ) : IsClosed {y | Chord κ T x y ∨ Chord κ T y x} :=
    (chord_closed continuous_const continuous_id).union (chord_closed continuous_id continuous_const)
  have h1 : ∀ y ∈ C.raw, Chord κ T y u ∨ Chord κ T u y :=
    fun y hy => closure_minimal (fun _ hx => C.raw_order ht hy hx) (hclosed y) hu
  exact Chord.ordered C.pos (closure_minimal (fun _ hy => (h1 _ hy).symm) (hclosed u) hv) hle

lemma between {u : E × ℝ} (hu : u ∈ C.K) : u.2 ∈ Icc (0:ℝ) 1 := by
  have h : C.raw ⊆ {x : E × ℝ | x.2 ∈ Icc (0:ℝ) 1} := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have h := C.interval _ _ hn
    exact ⟨(pow_pos C.ratio _).le.trans h.1,
      h.2.trans (pow_le_one₀ C.ratio.le C.ratio'.le)⟩
  exact closure_minimal h (isClosed_Icc.preimage continuous_snd) hu

lemma compact_K [FiniteDimensional ℝ E] : IsCompact C.K := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
  obtain ⟨T,hT,_⟩ := C.unit
  rw [Metric.isBounded_iff_subset_closedBall (C.data 0)]
  refine ⟨max (1/κ.a) 1, ?_⟩
  intro x hx
  have hh := C.between hx
  have h := (C.chord hT (C.vertex 0) hx (by rw [C.scale,pow_zero];exact hh.2)).1
  rw [C.scale,pow_zero] at h
  rw [mem_closedBall,Prod.dist_eq,dist_eq_norm,Real.dist_eq,C.scale,pow_zero]
  apply max_le_max
  · rw [le_div_iff₀ C.pos]
    linarith only [h,hh.1]
  · rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2]

lemma pos_block {x : E × ℝ} (hx : x ∈ C.K) (hp : 0 < x.2) :
    ∃ n, x ∈ C.block n ∧ r^(n+1) < x.2 := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hp C.ratio'
  have hb : IsClosed ((⋃ i ∈ Iio N, C.block i) ∪ {y : E × ℝ | y.2 ≤ r^N}) :=
    ((Set.finite_Iio N).isClosed_biUnion (fun i _ => (C.compact i).isClosed)).union
      (isClosed_le continuous_snd continuous_const)
  have hs : C.raw ⊆ (⋃ i ∈ Iio N, C.block i) ∪ {y : E × ℝ | y.2 ≤ r^N} := by
    intro y hy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hy
    rcases lt_or_ge n N with h|h
    · exact Or.inl (mem_biUnion h hn)
    · exact Or.inr ((C.interval n y hn).2.trans (pow_le_pow_of_le_one C.ratio.le C.ratio'.le h))
  have hh := (closure_minimal hs hb hx).resolve_right (not_le.mpr hN)
  obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp hh
  rcases (C.interval n x hn).1.eq_or_lt with he|he
  · obtain ⟨T,hT,_⟩ := C.unit
    have hm := ((C.around hn).2.1 T hT).1
    rw [C.scale,he,sub_self] at hm
    have eq := sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hm C.pos))
    have hd : C.data (n+1) = x := Prod.ext eq ((C.scale _).trans he)
    refine ⟨n+1,hd ▸ C.left (n+1),?_⟩
    rw [← he,pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos C.ratio _) C.ratio'
  · exact ⟨n,hn,he⟩

lemma trace_tangent {x : E × ℝ} (hx : x ∈ C.K) {q : E} (hm : IsMinOn (score κ q) C.K x) :
    ∃ T : E, ‖T‖ = 1 ∧ x.2*⟪q-κ.m • x.1,T⟫ ≤ -(x.2^2) ∧
      ∀ v ∈ C.K, v.2 ≤ x.2 → Chord κ T x v := by
  rcases (C.between hx).1.eq_or_lt with h|h
  · obtain ⟨T,hT,ht⟩ := C.unit
    exact ⟨T,ht,by rw [← h];norm_num,fun _ hv hl => C.chord hT hx hv hl⟩
  obtain ⟨n,hn,h'⟩ := C.pos_block hx h
  have hmin : IsMinOn (score κ q) (C.block n) x :=
    isMinOn_iff.mpr (fun _ hv => isMinOn_iff.mp hm _ (subset_closure (mem_iUnion.mpr ⟨n,hv⟩)))
  obtain ⟨T,hT,ht,hh⟩ := C.tangent n x hn h' q hmin
  exact ⟨T,ht,by linarith only [mul_le_mul_of_nonneg_left hh h.le],fun _ hv hl => C.chord hT hx hv hl⟩

lemma forward_le {i j : ℕ} (h : i ≤ j) : Forward C.V (C.q j-C.q i) := by
  intro T ht
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [show C.q (j+1)-C.q i=(C.q (j+1)-C.q j)+(C.q j-C.q i) by abel,inner_add_left]
    exact add_nonneg (C.forward j T ht) ih

lemma ahead {i j : ℕ} (h : i ≤ j) {u : E × ℝ} (hu : u ∈ C.block j) :
    score κ (C.q i) (C.data j) ≤ score κ (C.q i) u := by
  have hd := score_swap (κ:=κ) ((C.around hu).1.2 _ (C.forward_le h))
  linarith only [hd,C.start j u hu]

lemma behind {i j : ℕ} (h : j < i) {u : E × ℝ} (hu : u ∈ C.block j) :
    score κ (C.q i) (C.data (j+1)) ≤ score κ (C.q i) u := by
  have hd := score_swap (κ:=κ) ((C.around hu).2.2 _ (C.forward_le (Nat.succ_le_of_lt h)))
  linarith only [hd,C.finish j u hu]

lemma ahead_vertex {i j : ℕ} (h : i ≤ j) :
    score κ (C.q i) (C.data i) ≤ score κ (C.q i) (C.data j) := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact ih.trans (C.ahead h (C.right j))

lemma behind_vertex {i j : ℕ} (h : j ≤ i) :
    score κ (C.q i) (C.data i) ≤ score κ (C.q i) (C.data j) := by
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j h ih => exact ih.trans (C.behind h (C.left j))

theorem contact (i : ℕ) : IsMinOn (score κ (C.q i)) C.K (C.data i) := by
  apply IsMinOn.closure _ (score_cont _ _).continuousOn
  apply isMinOn_iff.mpr
  intro x hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  rcases le_or_gt i j with h|h
  · exact (C.ahead_vertex h).trans (C.ahead h hj)
  · exact (C.behind_vertex (Nat.succ_le_of_lt h)).trans (C.behind h hj)

variable [FiniteDimensional ℝ E]
lemma endpoint : ∃ k ∈ C.K, k.2 = 0 := by
  obtain ⟨k,hk,hm⟩ := C.compact_K.exists_isMinOn (f:=Prod.snd) ⟨_,C.vertex 0⟩
    continuous_snd.continuousOn
  refine ⟨k,hk,le_antisymm ?_ (C.between hk).1⟩
  by_contra! h
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one h C.ratio'
  exact (not_le.mpr hn) ((isMinOn_iff.mp hm _ (C.vertex n)).trans (C.scale n).le)

def trace : Trace E κ where
  K := C.K
  pos := C.pos
  compact := C.compact_K
  nonempty := ⟨_,C.vertex 0⟩
  nonneg _ h := (C.between h).1
  base := by
    obtain ⟨k,hk,he⟩ := C.endpoint
    obtain ⟨T,hT,_⟩ := C.unit
    refine ⟨k.1,?_⟩
    intro u hu
    have h := (C.chord hT hu hk (he.trans_le (C.between hu).1)).1
    rwa [he,sub_zero,norm_sub_rev] at h
  tangent _ h _ hm := C.trace_tangent h hm

#print axioms contact
end Segments
end PL01.Family
