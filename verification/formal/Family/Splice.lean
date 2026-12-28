import Family.Fan
/-! Concatenation of compact supported pieces with varying endpoint heights. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

structure Knot (E : Type*) where
  z : E
  w : ℝ
  t : E

namespace Knot
variable (a : Knot E)

def data := (a.z,a.w)
def grad := -(a.w • a.t)
def pt := a.z+a.grad
def slope (κ : Param) := supportSlope κ a.z a.grad
def value (κ : Param) := a.w^2/(2*κ.a)+‖a.grad‖^2/2

lemma value_eq (κ : Param) (ht : ‖a.t‖=1) :
    a.value κ=a.w^2*(1/(2*κ.a)+1/2) := by
  rw [value,grad,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ht]
  ring

def contact (κ : Param) (K : Set (E × ℝ)) :=
  a.data ∈ K ∧ IsMinOn (score κ (a.slope κ)) K a.data

end Knot

structure Segment (κ : Param) (U : Set E) (a b : Knot E) (K : Set (E × ℝ)) : Prop where
  tangentL : a.t ∈ U
  tangentR : b.t ∈ U
  compact : IsCompact K
  left : a.contact κ K
  right : b.contact κ K
  span : ∀ y ∈ K, y.2 ∈ Icc b.w a.w
  align : ∀ x ∈ K, ∀ y ∈ K, y.2 ≤ x.2 → Aligned κ U x y
  tangent : ∀ x ∈ K, b.w < x.2 → ∀ q : E, IsMinOn (score κ q) K x → Piece.normalOK κ U x q
  forward : Forward U (b.slope κ-a.slope κ)

namespace Segment
variable {a b c j : Knot E} {K L : Set (E × ℝ)} {v : E × ℝ}
variable (P : Segment κ U a b K) (Q : Segment κ U b c L)

include P
lemma from_left (hv : v ∈ K) : Aligned κ U a.data v := P.align _ P.left.1 _ hv (P.span _ hv).2
lemma to_right (hv : v ∈ K) : Aligned κ U v b.data := P.align _ hv _ P.right.1 (P.span _ hv).1

lemma boundary (hv : v ∈ K) (he : v.2 ≤ b.w) : v=b.data := by
  have h := ((P.to_right hv).1 a.t P.tangentL).1
  have he' : v.2=b.data.2 := le_antisymm he (P.span _ hv).1
  rw [he',sub_self] at h
  exact Prod.ext (sub_eq_zero.mp (norm_le_zero_iff.mp
    (nonpos_of_mul_nonpos_right h κ.ha))).symm he'

include Q

lemma cross {u v : E × ℝ} (hu : u ∈ K) (hv : v ∈ L) :
    Aligned κ U u v := Aligned.trans κ.ha (P.to_right hu) (Q.from_left hv)

lemma right_contact (hc : j.contact κ L) (hf : Forward U (j.slope κ-b.slope κ)) :
    j.contact κ (K ∪ L) := by
  refine ⟨Or.inr hc.1,isMinOn_iff.mpr ?_⟩
  intro v hv
  rcases hv with hv|hv
  · have h := score_swap (κ:=κ) ((P.to_right hv).2 _ hf)
    linarith only [h,isMinOn_iff.mp hc.2 _ Q.left.1,isMinOn_iff.mp P.right.2 _ hv]
  exact isMinOn_iff.mp hc.2 _ hv

lemma join : Segment κ U a c (K ∪ L) where
  tangentL := P.tangentL
  tangentR := Q.tangentR
  compact := P.compact.union Q.compact
  left := by
    refine ⟨Or.inl P.left.1,isMinOn_iff.mpr ?_⟩
    intro v hv
    rcases hv with hv|hv
    · exact isMinOn_iff.mp P.left.2 _ hv
    have h := score_swap (κ:=κ) ((Q.from_left hv).2 _ P.forward)
    linarith only [h,isMinOn_iff.mp P.left.2 _ P.right.1,isMinOn_iff.mp Q.left.2 _ hv]
  right := P.right_contact Q Q.right Q.forward
  span v hv := by
    rcases hv with hv|hv
    · exact ⟨((Q.span _ Q.left.1).1 : c.w ≤ b.w).trans (P.span _ hv).1,(P.span _ hv).2⟩
    · exact ⟨(Q.span _ hv).1,(Q.span _ hv).2.trans (P.span _ P.right.1).2⟩
  align u hu v hv h := by
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact P.align _ hu _ hv h
    · exact P.cross Q hu hv
    · have h1 := P.boundary hv (h.trans (Q.span _ hu).2)
      exact Q.align _ hu _ (h1.symm ▸ Q.left.1) h
    · exact Q.align _ hu _ hv h
  tangent v hv hl q hm := by
    have hQ (hv : v ∈ L) := Q.tangent _ hv hl q
      (isMinOn_iff.mpr (fun _ h => isMinOn_iff.mp hm _ (Or.inr h)))
    rcases hv with hv|hv
    · rcases lt_or_ge b.w v.2 with h|h
      · exact P.tangent _ hv h q (isMinOn_iff.mpr (fun _ h => isMinOn_iff.mp hm _ (Or.inl h)))
      exact hQ ((P.boundary hv h).symm ▸ Q.left.1)
    exact hQ hv
  forward v hv := by
    rw [show c.slope κ-a.slope κ=(c.slope κ-b.slope κ)+(b.slope κ-a.slope κ) by abel,inner_add_left]
    exact add_nonneg (Q.forward _ hv) (P.forward _ hv)

omit Q
def trace (S : Sector κ U) (hb : b.w=0) : Trace E κ where
  K := K
  pos := κ.ha
  nonempty := ⟨_,P.left.1⟩
  compact := P.compact
  nonneg v hv := hb ▸ (P.span _ hv).1
  base := ⟨b.z,fun v hv => by
    have h := ((P.to_right hv).1 a.t P.tangentL).1
    rw [Knot.data,hb] at h
    simpa only [sub_zero,norm_sub_rev v.1 b.z] using h⟩
  tangent v hv q hm := by
    rcases (P.span _ hv).1.eq_or_lt with he|he
    · exact ⟨_,S.unit _ P.tangentL,by rw [← he,hb];norm_num,
        fun _ hu h => (P.align _ hv _ hu h).1 _ P.tangentL⟩
    obtain ⟨T,hT,ht,hq⟩ := P.tangent _ hv he q hm
    have hp : 0 < v.2 := hb ▸ he
    exact ⟨T,ht,by linarith only [mul_le_mul_of_nonneg_left hq hp.le],
      fun _ hu h => (P.align _ hv _ hu h).1 _ hT⟩
end Segment

#print axioms Segment.join
end PL01.Family.Schedule
