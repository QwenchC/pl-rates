import Family.Global
import PL01.Basin
/-! The finite-horizon construction. Keep all sample points through N,
then continue in a straight line to a unique minimizer. -/
open Set Real Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Param} {r : ℝ}

/-- Data for replacing everything after vertex N by a straight tail. -/
structure Tail (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (κ : Param) (r : ℝ) where
  C : Segments E κ r
  N : ℕ
  T : E
  inV : T ∈ C.V
  unit : ‖T‖=1
  angle : ∀ u ∈ C.V, cone κ ≤ ⟪u,T⟫
  slope : ⟪C.q N-κ.m • (C.data N).1,T⟫ = -(r^N)

namespace Tail
variable (D : Tail E κ r)
def w := r^D.N
def base := (D.C.data D.N).1
def dur := D.w/κ.a
def endPt := D.base+D.dur • D.T
def head := D.C.K ∩ {u : E × ℝ | D.w ≤ u.2}

lemma wpos : 0 < D.w := pow_pos D.C.ratio _
lemma dpos : 0 < D.dur := div_pos D.wpos D.C.pos
lemma ad : κ.a*D.dur = D.w := mul_div_cancel₀ _ D.C.pos.ne'

def edge : Piece κ D.C.V where
  pos := D.C.pos
  w := D.w
  time := D.dur
  dur := D.dpos.le
  path t := D.base+t • D.T
  T _ := D.T
  norm _ _ := D.unit
  inSector _ _ := D.inV
  cone _ _ := D.angle
  der t _ := by
    apply HasDerivAt.hasDerivWithinAt
    simpa using ((hasDerivAt_id' t).smul_const D.T).const_add D.base

def K := D.head ∪ D.edge.graph

lemma sample (t : ℝ) :
    D.edge.sample t = (D.base+t • D.T,D.w-κ.a*t) := rfl

lemma edge_start : D.edge.sample 0 = D.C.data D.N := by
  rw [D.sample]
  simp [base,w,← D.C.scale D.N]

lemma edge_end : D.edge.sample D.edge.time = (D.endPt,0) := by
  change D.edge.sample D.dur = _
  rw [D.sample,D.ad,sub_self]
  rfl

lemma end_mem : (D.endPt,0) ∈ D.K := Or.inr (D.edge_end ▸ D.edge.right)
lemma start_mem : D.C.data D.N ∈ D.edge.graph := D.edge_start ▸ D.edge.left

lemma interval {u : E × ℝ} (hu : u ∈ D.edge.graph) : u.2 ∈ Icc (0:ℝ) D.w := by
  have h := D.edge.between hu
  rw [D.edge_end,D.edge_start,D.C.scale] at h
  exact h

lemma vertex {i : ℕ} (hi : i ≤ D.N) : D.C.data i ∈ D.K := by
  left
  refine ⟨D.C.vertex i,?_⟩
  change r^D.N ≤ (D.C.data i).2
  rw [D.C.scale]
  exact pow_le_pow_of_le_one D.C.ratio.le D.C.ratio'.le hi

lemma head_i {i : ℕ} (hi : i < D.N) : D.C.block i ⊆ D.head := by
  intro u hu
  exact ⟨subset_closure (mem_iUnion.mpr ⟨i,hu⟩),
    le_trans (pow_le_pow_of_le_one D.C.ratio.le D.C.ratio'.le hi) (D.C.interval _ _ hu).1⟩

lemma junction {u : E × ℝ} (hu : u ∈ D.head) (he : u.2 = D.w) : u = D.C.data D.N := by
  have he' : u.2 = (D.C.data D.N).2 := by rw [D.C.scale];exact he
  have ht := (D.C.chord D.inV hu.1 (D.C.vertex D.N) he'.ge).1
  rw [he',sub_self] at ht
  have hq := norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right ht D.C.pos)
  exact Prod.ext (sub_eq_zero.mp hq).symm he'

lemma front {u : E × ℝ} (hu : u ∈ D.head) (hn : u ∉ D.edge.graph) : D.w < u.2 := by
  apply lt_of_le_of_ne hu.2
  intro he
  exact hn ((D.junction hu he.symm).symm ▸ D.start_mem)

lemma chord {T : E} (ht : T ∈ D.C.V) {u v : E × ℝ} (hu : u ∈ D.K)
    (hv : v ∈ D.K) (hle : v.2 ≤ u.2) : Chord κ T u v := by
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact D.C.chord ht hu.1 hv.1 hle
  · have he : (D.C.data D.N).2=D.w := D.C.scale _
    exact (D.C.chord ht hu.1 (D.C.vertex D.N) (he.le.trans hu.2)).trans D.C.pos
      ((D.edge.align D.start_mem hv ((D.interval hv).2.trans he.ge)).1 T ht)
  · have he := le_antisymm (hle.trans (D.interval hu).2) hv.2
    rw [D.junction hv he] at hle ⊢
    exact (D.edge.align hu D.start_mem hle).1 T ht
  exact (D.edge.align hu hv hle).1 T ht

lemma nonneg {u : E × ℝ} (hu : u ∈ D.K) : 0 ≤ u.2 := by
  rcases hu with hu|hu
  · exact (D.C.between hu.1).1
  exact (D.interval hu).1

lemma tangent {u : E × ℝ} (hu : u ∈ D.K) (hp : 0 < u.2)
    {q : E} (hm : IsMinOn (score κ q) D.K u) : Piece.normalOK κ D.C.V u q := by
  by_cases he : u ∈ D.edge.graph
  · exact D.edge.tangent he (by rw [D.edge_end];exact hp)
      (isMinOn_iff.mpr (fun v hv => isMinOn_iff.mp hm v (Or.inr hv)))
  have hb := hu.resolve_right he
  obtain ⟨i,hi,hw⟩ := D.C.pos_block hb.1 hp
  have hl : i < D.N := by
    by_contra! hl
    exact (D.front hb he).not_ge ((D.C.interval i u hi).2.trans
      (pow_le_pow_of_le_one D.C.ratio.le D.C.ratio'.le hl))
  exact D.C.tangent i u hi hw q (isMinOn_iff.mpr
    (fun v hv => isMinOn_iff.mp hm v (Or.inl (D.head_i hl hv))))

variable [FiniteDimensional ℝ E]

def trace : Trace E κ where
  K := D.K
  pos := D.C.pos
  compact := (D.C.compact_K.inter_right (isClosed_le continuous_const continuous_snd)).union D.edge.compact
  nonempty := ⟨_,D.end_mem⟩
  nonneg _ hu := D.nonneg hu
  base := by
    refine ⟨D.endPt,?_⟩
    intro u hu
    have h := (D.chord D.inV hu D.end_mem (D.nonneg hu)).1
    change κ.a*‖D.endPt-u.1‖ ≤ u.2-0 at h
    rwa [sub_zero,norm_sub_rev] at h
  tangent u hu q hm := by
    rcases (D.nonneg hu).eq_or_lt with hp|hp
    · exact ⟨D.T,D.unit,by rw [← hp];norm_num,fun _ hv hl => D.chord D.inV hu hv hl⟩
    obtain ⟨T,hT,ht,he⟩ := D.tangent hu hp hm
    exact ⟨T,ht,by linarith only [mul_le_mul_of_nonneg_left he hp.le],fun _ hv hl => D.chord hT hu hv hl⟩

omit [FiniteDimensional ℝ E] in
lemma end_support {u : E × ℝ} (hu : u ∈ D.edge.graph) :
    score κ (D.C.q D.N) (D.C.data D.N) ≤ score κ (D.C.q D.N) u := by
  obtain ⟨t,ht,rfl⟩ := hu
  let g := D.C.q D.N-κ.m • D.base
  have he : supportSlope κ D.base g = D.C.q D.N := sub_add_cancel _ _
  have hv : (D.base,D.w) = D.C.data D.N := by simp [base,w,← D.C.scale D.N]
  have hg : ⟪g,D.T⟫ = -D.w := D.slope
  have hd := score_diff (κ:=κ) D.C.pos D.base g (t • D.T) D.w t
  rw [he,hv,real_inner_smul_right,hg] at hd
  rw [D.sample]
  rw [norm_smul,D.unit,mul_one,Real.norm_eq_abs,sq_abs] at hd
  have ha := mul_nonneg κ.Apos.le (sq_nonneg t)
  unfold Param.A at ha
  linarith only [hd,ha]

omit [FiniteDimensional ℝ E] in
theorem contact {i : ℕ} (hi : i ≤ D.N) : IsMinOn (score κ (D.C.q i)) D.K (D.C.data i) := by
  apply isMinOn_iff.mpr
  intro u hu
  rcases hu with hu|hu
  · exact isMinOn_iff.mp (D.C.contact i) u hu.1
  have hb : (D.C.data D.N).2=D.w := D.C.scale _
  have hm := score_swap (κ:=κ)
    ((D.edge.align D.start_mem hu ((D.interval hu).2.trans hb.ge)).2 _ (D.C.forward_le hi))
  have h0 := D.end_support hu
  have h1 := isMinOn_iff.mp (D.C.contact i) (D.C.data D.N) (D.C.vertex D.N)
  linarith only [hm,h0,h1]

end Tail
namespace Pattern
variable {d : ℝ} (C : Pattern κ d r) (D : Axes E)

def cutTail (n : ℕ) : Tail E κ r where
  C := C.chain D
  N := n
  T := (C.basis D n).T (arctan C.z)
  inV := by
    change _ ∈ C.sector D
    rw [← C.basis_sector D n]
    exact mem_image_of_mem _ (left_mem_Icc.mpr C.angle_gt.le)
  unit := (C.basis D n).Tnorm _
  angle T hT := by
    apply C.sector_chord D hT
    rw [← C.basis_sector D n]
    exact mem_image_of_mem _ (left_mem_Icc.mpr C.angle_gt.le)
  slope := by
    change ⟪supportSlope κ (C.basePt D n) (C.gradAt D n)-κ.m • C.basePt D n,_⟫ = _
    rw [supportSlope,add_sub_cancel_right,gradAt,C.start_frame,
      inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      (C.basis D n).Tnorm,(C.basis D n).NT,sub_self,sin_zero]
    ring

variable [FiniteDimensional ℝ E] [CompleteSpace E]
def finite (n : ℕ) := (C.cutTail D n).trace.objective

lemma finite_hit {i n : ℕ} (hi : i ≤ n) :
    (C.finite D n).g (C.iteratePt D i) = C.gradAt D i ∧
    (C.finite D n).f (C.iteratePt D i) = (r^2)^i*(1/(2*κ.a)+(M C.z)^2/2) := by
  have H := (C.cutTail D n).trace.at_score_min
    ((C.cutTail D n).vertex hi) ((C.cutTail D n).contact hi)
  refine ⟨H.1,H.2.trans ?_⟩
  exact ((C.hit D i).2.symm.trans (C.value D i))

lemma finite_trajectory {i n : ℕ} (hi : i ≤ n) :
    (PL01.step (C.finite D n) (1+d))^[i] (C.iteratePt D 0) = C.iteratePt D i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := (Nat.le_succ i).trans hi
    rw [Function.iterate_succ_apply',ih h,PL01.step,(C.finite_hit D h).1,C.step_relation]

lemma finite_ratio (n : ℕ) :
    (C.finite D n).f ((PL01.step (C.finite D n) (1+d))^[n] (C.iteratePt D 0)) =
      (r^2)^n*(C.finite D n).f (C.iteratePt D 0) := by
  rw [C.finite_trajectory D le_rfl,(C.finite_hit D le_rfl).2,
    (C.finite_hit D (Nat.zero_le n)).2,pow_zero,one_mul]

#print axioms finite_ratio
end Pattern
end PL01.Family
