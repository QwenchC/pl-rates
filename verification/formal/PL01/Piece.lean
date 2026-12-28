import PL01.Turn
/-! A differentiable piece of the trace and a junction of two such pieces. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma right_test {x t c : ℝ} {f : ℝ → ℝ} (hx : 0 ≤ x) (ht : x < t)
    (hd : HasDerivWithinAt f c (Icc 0 t) x) (hm : IsMinOn f (Icc 0 t) x) : 0 ≤ c := by
  have h : t-x ∈ posTangentConeAt (Icc 0 t) x :=
    sub_mem_posTangentConeAt_of_segment_subset (by
      rw [segment_eq_Icc ht.le]; exact Icc_subset_Icc_left hx)
  have h1 : 0 ≤ (t-x)*c := by
    simpa only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self,smul_eq_mul]
      using! hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd h
  exact nonneg_of_mul_nonneg_right h1 (sub_pos.mpr ht)

structure Piece (a : ℝ) (V : Set E) where
  pos : 0 < a
  w : ℝ
  time : ℝ
  dur : 0 ≤ time
  path : ℝ → E
  T : ℝ → E
  norm : ∀ t ∈ Icc 0 time, ‖T t‖ = 1
  inSector : ∀ t ∈ Icc 0 time, T t ∈ V
  cone : ∀ t ∈ Icc 0 time, ∀ u ∈ V, PL01.cone a ≤ ⟪u,T t⟫
  der : ∀ t ∈ Icc 0 time, HasDerivWithinAt path (T t) (Icc 0 time) t

namespace Piece
variable {a : ℝ} {V : Set E} (P : Piece a V)

def sample (s : ℝ) := (P.path s,P.w-a*s)
def graph := P.sample '' Icc 0 P.time

lemma cont : ContinuousOn P.path (Icc 0 P.time) := fun s hs => (P.der s hs).continuousWithinAt
lemma compact : IsCompact P.graph :=
  isCompact_Icc.image_of_continuousOn (P.cont.prodMk (by fun_prop))
lemma left : P.sample 0 ∈ P.graph := mem_image_of_mem _ (left_mem_Icc.mpr P.dur)
lemma right : P.sample P.time ∈ P.graph := mem_image_of_mem _ (right_mem_Icc.mpr P.dur)

lemma variation {u : E} {b : ℝ} (h : ∀ t ∈ Icc 0 P.time, b ≤ ⟪u,P.T t⟫) :
    MonotoneOn (fun t => ⟪u,P.path t⟫ - b*t) (Icc 0 P.time) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f':=fun t => ⟪u,P.T t⟫-b)
  · have hcont := P.cont
    fun_prop
  · intro t ht
    have hd := ((hasDerivWithinAt_const t (Icc 0 P.time) u).inner ℝ
      (P.der _ (interior_subset ht))).sub ((hasDerivWithinAt_id t _).const_mul b)
    rw [inner_zero_left,add_zero,mul_one] at hd
    exact hd.mono interior_subset
  · exact fun t ht => sub_nonneg.mpr (h t (interior_subset ht))

lemma aligned {s t : ℝ} (hs : s ∈ Icc 0 P.time) (ht : t ∈ Icc 0 P.time) (hst : s ≤ t) :
    Aligned a V (P.sample s) (P.sample t) := by
  constructor
  · intro u hu
    constructor
    · have hh := (convex_Icc (0:ℝ) P.time).norm_image_sub_le_of_norm_hasDerivWithin_le
        P.der (fun _ h => (P.norm _ h).le) hs ht
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst),one_mul] at hh
      simp only [sample]
      linarith only [mul_le_mul_of_nonneg_left hh P.pos.le]
    · have hh := P.variation (u:=u) (b:=PL01.cone a) (fun _ h => P.cone _ h u hu) hs ht hst
      simp only [sample,inner_sub_right]
      linarith only [mul_le_mul_of_nonneg_left hh P.pos.le]
  · intro q hq
    have hh := P.variation (u:=q) (b:=0) (fun _ h => hq _ (P.inSector _ h)) hs ht hst
    simp only [sample,inner_sub_right]
    linarith only [hh]

lemma time_le {s t : ℝ} (h : (P.sample t).2 ≤ (P.sample s).2) : s ≤ t := by
  apply le_of_mul_le_mul_left _ P.pos
  simp only [sample] at h
  linarith
lemma time_lt {s t : ℝ} (h : (P.sample t).2 < (P.sample s).2) : s < t := by
  apply lt_of_mul_lt_mul_left _ P.pos.le
  simp only [sample] at h
  linarith

lemma between {u : E × ℝ} (hu : u ∈ P.graph) : u.2 ∈ Icc (P.sample P.time).2 (P.sample 0).2 := by
  obtain ⟨t,ht,rfl⟩ := hu
  simp only [sample]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ht.2 P.pos.le]
  · linarith only [mul_nonneg P.pos.le ht.1]
lemma align {u v : E × ℝ} (hu : u ∈ P.graph) (hv : v ∈ P.graph) (h : v.2 ≤ u.2) :
    Aligned a V u v := by
  obtain ⟨s,hs,rfl⟩ := hu
  obtain ⟨t,ht,rfl⟩ := hv
  exact P.aligned hs ht (P.time_le h)

def normalOK (V : Set E) (u : E × ℝ) (q : E) :=
  ∃ T ∈ V, ‖T‖=1 ∧ ⟪q-(1/2:ℝ) • u.1,T⟫ ≤ -u.2

lemma tangent {u : E × ℝ} (hu : u ∈ P.graph) (hlt : (P.sample P.time).2 < u.2)
    {q : E} (hm : IsMinOn (score a q) P.graph u) : normalOK V u q := by
  obtain ⟨s,hs,rfl⟩ := hu
  have hh := P.time_lt hlt
  have hx : IsMinOn (fun t => score a q (P.sample t)) (Icc 0 P.time) s :=
    isMinOn_iff.mpr (fun _ h => isMinOn_iff.mp hm _ (mem_image_of_mem _ h))
  have hp := P.der s hs
  have h1 := (((((hasDerivWithinAt_id s (Icc 0 P.time)).const_mul a).const_sub P.w).pow
    2).div_const (2*a)).add (hp.norm_sq.const_mul (1/4))
  have h2 := h1.sub ((hasDerivWithinAt_const s _ q).inner ℝ hp)
  have hd := right_test hs.1 hh h2 hx
  refine ⟨P.T s,P.inSector s hs,P.norm s hs,?_⟩
  simp only [sample,inner_sub_left,real_inner_smul_left]
  have ha := P.pos
  norm_num at hd
  field_simp at hd
  linarith only [hd]
end Piece

structure JoinPieces (a : ℝ) (V : Set E) where
  first : Piece a V
  second : Piece a V
  join : first.sample first.time = second.sample 0

namespace JoinPieces
variable {a : ℝ} {V : Set E} (J : JoinPieces a V)

def graph := J.first.graph ∪ J.second.graph
def start := J.first.sample 0
def finish := J.second.sample J.second.time
lemma compact : IsCompact J.graph := J.first.compact.union J.second.compact
lemma left : J.start ∈ J.graph := Or.inl J.first.left
lemma right : J.finish ∈ J.graph := Or.inr J.second.right

lemma interval {x : E × ℝ} (hx : x ∈ J.graph) : x.2 ∈ Icc J.finish.2 J.start.2 := by
  have h1 := (J.first.between J.first.left).1
  rw [J.join] at h1
  have h2 := (J.second.between J.second.left).1
  rw [← J.join] at h2
  rcases hx with hx|hx
  · exact ⟨h2.trans (J.first.between hx).1,(J.first.between hx).2⟩
  · exact ⟨(J.second.between hx).1,(J.second.between hx).2.trans h1⟩

lemma cross {x y : E × ℝ} (hx : x ∈ J.first.graph) (hy : y ∈ J.second.graph) :
    Aligned a V x y := by
  have ha := J.first.align hx J.first.right (J.first.between hx).1
  rw [J.join] at ha
  exact Aligned.trans J.first.pos ha (J.second.align J.second.left hy (J.second.between hy).2)

lemma in_second {x : E × ℝ} (hx : x ∈ J.first.graph) (hh : x.2 ≤ (J.first.sample J.first.time).2) :
    x ∈ J.second.graph := by
  obtain ⟨s,hs,rfl⟩ := hx
  rw [le_antisymm hs.2 (J.first.time_le hh),J.join]
  exact J.second.left

lemma align {x y : E × ℝ} (hx : x ∈ J.graph) (hy : y ∈ J.graph) (hle : y.2 ≤ x.2) :
    Aligned a V x y := by
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact J.first.align hx hy hle
  · exact J.cross hx hy
  · have he := hle.trans (J.second.between hx).2
    rw [← J.join] at he
    exact J.second.align hx (J.in_second hy he) hle
  · exact J.second.align hx hy hle

lemma tangent {x : E × ℝ} (hx : x ∈ J.graph) (hl : J.finish.2 < x.2)
    {q : E} (hm : IsMinOn (score a q) J.graph x) : Piece.normalOK V x q := by
  have tail (hh : x ∈ J.second.graph) : Piece.normalOK V x q :=
    J.second.tangent hh hl (isMinOn_iff.mpr (fun _ h => isMinOn_iff.mp hm _ (Or.inr h)))
  rcases hx with hx|hx
  · rcases lt_or_ge (J.first.sample J.first.time).2 x.2 with hh|hh
    · exact J.first.tangent hx hh (isMinOn_iff.mpr (fun _ h => isMinOn_iff.mp hm _ (Or.inl h)))
    · exact tail (J.in_second hx hh)
  · exact tail hx
end JoinPieces
end PL01
