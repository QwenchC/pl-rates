import Family.Zigzag
/-! Strict line minima in the convex case, including lower curvature zero. -/
open Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Param} {d r p ℓ : ℝ}

namespace Pattern
variable (C : Pattern κ d r) (D : Axes E)
lemma flat_exposed (i : ℕ) {u : E × ℝ} (hu : u ∈ (C.chain D).K)
    (he : u.2^2/(2*κ.a)=(r^i)^2/(2*κ.a)+⟪C.gradAt D i,u.1-C.basePt D i⟫) :
    r^i*‖u.1-C.basePt D i‖ ≤ -2*⟪C.gradAt D i,u.1-C.basePt D i⟫ := by
  have ha := κ.ha
  have hr := pow_pos C.rpos i
  rcases le_total (r^i) u.2 with hw|hw
  · have h := C.past_strong D i hu hw
    have he' : ‖u.1-C.basePt D i‖^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right (by linarith only [he,h] : κ.a/2*‖u.1-C.basePt D i‖^2 ≤ 0)
        (by positivity)
    have eq := sq_eq_zero_iff.mp (le_antisymm he' (sq_nonneg _))
    simp [sub_eq_zero.mp (norm_eq_zero.mp eq)]
  have hv : κ.a*‖u.1-C.basePt D i‖ ≤ r^i-u.2 :=
    ((C.chain D).chord (C.in_sector_end D) ((C.chain D).vertex i) hu hw).1
  have h0 := (C.chain D).between hu
  apply le_of_mul_le_mul_left _ ha
  field_simp at he
  linarith only [he,mul_le_mul_of_nonneg_left hv hr.le,mul_nonneg h0.1 (sub_nonneg.mpr hw)]

variable [FiniteDimensional ℝ E] [CompleteSpace E]
lemma flat_vertex (hm : κ.m=0) (i : ℕ) (y : E)
    (hy : ⟪C.gradAt D i,y-C.iteratePt D i⟫=0)
    (he : (C.model D).f y ≤ (C.model D).f (C.iteratePt D i)) :
    y = C.iteratePt D i := by
  let T := (C.chain D).trace
  let o := C.basePt D i
  let g := C.gradAt D i
  let c := (r^i)^2/(2*κ.a)
  let u := T.lift.pt y
  have hu : u ∈ hull T.S := T.lift.mem y
  let L := Form.slack (o,c) g
  have hs : ∀ v ∈ T.S, 0 ≤ L.f v := by
    rintro _ ⟨v,hv,rfl⟩
    have h := isMinOn_iff.mp ((C.chain D).contact i) v hv
    change score κ (supportSlope κ o g) (o,r^i) ≤ score κ (supportSlope κ o g) v at h
    simp only [L,Form.slack,tag,height,score,supportSlope,hm,zero_div,zero_mul,add_zero,zero_smul,
      inner_sub_right] at h ⊢
    unfold c
    linarith only [h]
  have hh : 0 ≤ u.2-c-⟪g,u.1-o⟫ := L.extend hs hu
  rw [(C.hit D i).2] at he
  change energy κ.m u+‖y-u.1‖^2/2 ≤ c+‖g‖^2/2 at he
  rw [energy,hm,zero_div,zero_mul,sub_zero] at he
  change ⟪g,y-(o+g)⟫=0 at hy
  rw [inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq] at hy
  have hd : ‖y-u.1-g‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,real_inner_comm g (y-u.1)]
    rw [inner_sub_right]
    rw [inner_sub_right] at hh
    linarith only [hy,he,hh]
  have he' := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))))
  have hf : ⟪g,u.1-o⟫=0 := by
    rw [show u.1-o=y-(o+g) by rw [← he'];abel]
    rw [inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq]
    exact hy
  rw [hf] at hh
  rw [he'] at he
  have hz : L.f u=0 := by
    change u.2-c-⟪g,u.1-o⟫=0
    rw [hf]
    linarith only [hh,he]
  let V := u.1-o
  let W := -(r^i • V)-(2*‖V‖) • g
  have hW : 0 ≤ (testForm W o 0).f u := by
    apply L.face _ T.Kcompact hs hu hz
    rintro _ ⟨v,hv,rfl⟩ hn
    simp only [L,Form.slack,tag,height,hm,zero_div,zero_mul,add_zero] at hn
    have hx := C.flat_exposed D i hv (by change v.2^2/(2*κ.a)=c+⟪g,v.1-o⟫;linarith only [hn])
    have hb := real_inner_le_norm V (v.1-o)
    change 0 ≤ ⟪W,v.1-o⟫-0
    rw [show W= -(r^i • V)-(2*‖V‖) • g by rfl,inner_sub_left,inner_neg_left,
      real_inner_smul_left,real_inner_smul_left]
    change r^i*‖v.1-o‖ ≤ -2*⟪g,v.1-o⟫ at hx
    linarith only [mul_le_mul_of_nonneg_left hx (norm_nonneg V),
      mul_le_mul_of_nonneg_left hb (pow_pos C.rpos i).le]
  change 0 ≤ ⟪W,u.1-o⟫-0 at hW
  unfold W V at hW
  rw [inner_sub_left,inner_neg_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hf,mul_zero,sub_zero,sub_zero,neg_nonneg] at hW
  have hV := nonpos_of_mul_nonpos_right hW (pow_pos C.rpos i)
  have hU := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hV (sq_nonneg _))))
  change y = o+g
  rw [← hU,← he']
  abel

lemma strict_support (hl : 0 ≤ κ.lower) (i : ℕ) (y : E)
    (hy : ⟪C.gradAt D i,y-C.iteratePt D i⟫=0)
    (he : (C.model D).f y ≤ (C.model D).f (C.iteratePt D i)) :
    y = C.iteratePt D i := by
  rcases hl.eq_or_lt with h|h
  · apply C.flat_vertex D _ i y hy he
    rw [Param.lower,eq_div_iff κ.hn.ne',zero_mul] at h
    exact neg_eq_zero.mp h.symm
  have hh := (C.chain D).trace.objective_lower (C.iteratePt D i) y
  change (C.model D).f _+⟪(C.model D).g _,y-C.iteratePt D i⟫+_ ≤ (C.model D).f y at hh
  rw [(C.hit D i).1,hy] at hh
  by_contra hn
  have h0 := norm_sub_pos_iff.mpr hn
  linarith only [hh,he,mul_pos (half_pos h) (pow_pos h0 2)]

#print axioms strict_support
end Pattern
end PL01.Family
