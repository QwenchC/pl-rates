import Family.Tail
/-! A global quadratic minorant at the last retained iterate. -/
open Set Real Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {κ : Param} {d r : ℝ}
namespace Trace
lemma hull_strong {S : Set (E × ℝ)} {o g : E} {c : ℝ}
    (hs : ∀ v ∈ S, c+⟪g,v.1-o⟫+κ.a/2*‖v.1-o‖^2 ≤ energy κ.m v)
    (u : E × ℝ) (hu : u ∈ hull S) : c+⟪g,u.1-o⟫+κ.a/2*‖u.1-o‖^2 ≤ energy κ.m u := by
  let q := g+(κ.m • u.1 + κ.a • (u.1-o))
  let B := c+⟪g,u.1-o⟫+κ.a/2*‖u.1-o‖^2 + κ.m/2*‖u.1‖^2
  have hh : ∀ v ∈ S, 0 ≤ (Form.slack (u.1,B) q).f v := by
    intro v hv
    have h := hs v hv
    unfold energy at h
    have h1 := mul_nonneg κ.hA.le (sq_nonneg ‖v.1-u.1‖)
    have h2 : ‖v.1-u.1‖^2 = ‖v.1-o-(u.1-o)‖^2 := by congr 2;abel
    rw [norm_sub_sq_real,real_inner_comm u.1 v.1] at h1
    rw [norm_sub_sq_real (v.1-o),real_inner_comm (u.1-o) (v.1-o)] at h2
    have h3 := congrArg (fun x => κ.a*x) h2
    rw [norm_sub_sq_real v.1 u.1,real_inner_comm u.1 v.1] at h3
    change 0 ≤ v.2-B-⟪q,v.1-u.1⟫
    unfold q B
    rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right (𝕜:=ℝ) u.1,
      real_inner_self_eq_norm_sq,show v.1-u.1=v.1-o-(u.1-o) by abel,
      inner_sub_right (𝕜:=ℝ) g (v.1-o),inner_sub_right (𝕜:=ℝ) (u.1-o),
      real_inner_self_eq_norm_sq]
    linarith only [h,h1,h3]
  have he := Form.extend _ hh hu
  simp only [Form.slack,sub_self,inner_zero_right,sub_zero,B] at he
  unfold energy
  linarith only [he]


variable [CompleteSpace E]
lemma strong_at (C : Trace E κ) {o g : E} {c : ℝ}
    (h : ∀ v ∈ C.K, c+⟪g,v.1-o⟫+κ.a/2*‖v.1-o‖^2 ≤ v.2^2/(2*κ.a)) (y : E) :
    c+‖g‖^2/2+⟪g,y-(o+g)⟫+κ.p/2*‖y-(o+g)‖^2 ≤ C.objective.f y := by
  have hs : ∀ v ∈ C.S, c+⟪g,v.1-o⟫+κ.a/2*‖v.1-o‖^2 ≤ energy κ.m v := by
    rintro _ ⟨v,hv,rfl⟩
    rw [energy_tag]
    exact h v hv
  let u := C.lift.pt y
  have hh := hull_strong hs u (C.lift.mem y)
  have he := quadratic_sum κ.ha (y-(o+g)) (u.1-o) 0
  rw [sub_zero,sub_zero] at he
  change _ ≤ energy κ.m u+‖y-u.1‖^2/2
  rw [show y-u.1=g+(y-(o+g)-(u.1-o)) by abel,norm_add_sq_real,inner_sub_right (𝕜:=ℝ) g (y-(o+g)),Param.p]
  linarith only [hh,he]
end Trace

namespace Pattern
variable (C : Pattern κ d r) (D : Axes E)
lemma start_forward :
    Forward (C.sector D) (D.N (arctan C.z)) := by
  rintro _ ⟨s,hs,rfl⟩
  rw [D.NT]
  exact sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs.1)
    (by linarith [C.angle',pi_pos,hs.2,arctan_nonneg.mpr C.base])

lemma past_align (i : ℕ) {u : E × ℝ} (hu : u ∈ (C.chain D).K) (hw : r^i ≤ u.2) :
    Aligned κ (C.sector D) u (C.basePt D i,r^i) := by
  let J := C.chain D
  obtain ⟨j,hj,h⟩ := J.pos_block hu ((pow_pos C.rpos i).trans_le hw)
  have hm := (J.interval _ _ hj).2
  rcases lt_or_ge j i with hji|hji
  · exact Aligned.trans C.pos (J.around hj).2 (J.span hji)
  · have hji' : j ≤ i := by
      by_contra! hn
      have h0 : r^(i+1)<r^i := by rw [pow_succ];exact mul_lt_of_lt_one_right (pow_pos C.rpos _) C.rlt
      exact h0.not_ge (hw.trans (hm.trans (pow_le_pow_of_le_one C.rpos.le C.rlt.le hn)))
    have he := le_antisymm hji hji'
    subst j
    exact J.align i _ hj _ (J.left i) hw

lemma past_strong (i : ℕ) {u : E × ℝ} (hu : u ∈ (C.chain D).K) (hw : r^i ≤ u.2) :
    (r^i)^2/(2*κ.a)+⟪C.gradAt D i,u.1-C.basePt D i⟫+
      κ.a/2*‖u.1-C.basePt D i‖^2 ≤ u.2^2/(2*κ.a) := by
  let F := C.basis D i
  let v := u.1-C.basePt D i
  have h := C.past_align D i hu hw
  have hn := C.start_forward F
  rw [C.basis_sector] at hn
  have h1 : ⟪F.N (arctan C.z),v⟫ ≤ 0 := by
    have h' : 0 ≤ ⟪F.N (arctan C.z),C.basePt D i-u.1⟫ := h.2 _ hn
    rwa [← neg_sub,inner_neg_right,neg_nonneg] at h'
  have h2 : κ.a*‖v‖ ≤ u.2-r^i := by
    unfold v
    rw [norm_sub_rev]
    exact (h.1 _ (C.in_sector_end D)).1
  have h3 : -⟪F.T (arctan C.z),v⟫ ≤ ‖v‖ := by
    have h' := abs_real_inner_le_norm (F.T (arctan C.z)) v
    rw [F.Tnorm,one_mul] at h'
    exact (neg_le_abs _).trans h'
  have ha := κ.ha
  have hr := pow_pos C.rpos i
  have h4 : ⟪C.gradAt D i,v⟫ ≤ r^i*‖v‖ := by
    rw [gradAt,C.start_frame,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    unfold F at h1 h3
    linarith only [mul_le_mul_of_nonneg_left h3 hr.le,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg C.base hr.le) h1]
  have hh := pow_le_pow_left₀ (show 0 ≤ r^i+κ.a*‖v‖ by positivity)
    (show r^i+κ.a*‖v‖ ≤ u.2 by linarith only [h2]) 2
  change _+⟪C.gradAt D i,v⟫+κ.a/2*‖v‖^2 ≤ _
  field_simp
  linarith only [hh,mul_le_mul_of_nonneg_left h4 ha.le]

lemma cut_strong (i : ℕ) (u : E × ℝ) (hu : u ∈ (C.cutTail D i).K) :
    (r^i)^2/(2*κ.a)+⟪C.gradAt D i,u.1-C.basePt D i⟫+
      κ.a/2*‖u.1-C.basePt D i‖^2 ≤ u.2^2/(2*κ.a) := by
  rcases hu with hu|hu
  · exact C.past_strong D i hu.1 hu.2
  obtain ⟨t,_,rfl⟩ := hu
  let F := C.basis D i
  rw [(C.cutTail D i).sample]
  change (r^i)^2/(2*κ.a)+⟪C.gradAt D i,C.basePt D i+t • F.T (arctan C.z)-C.basePt D i⟫+
      κ.a/2*‖C.basePt D i+t • F.T (arctan C.z)-C.basePt D i‖^2 ≤ (r^i-κ.a*t)^2/(2*κ.a)
  rw [add_sub_cancel_left,norm_smul,F.Tnorm,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_right,gradAt,C.start_frame,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,F.NT,sub_self,sin_zero,real_inner_self_eq_norm_sq,F.Tnorm]
  have ha := κ.ha
  field_simp
  exact le_of_eq (by ring)

variable [FiniteDimensional ℝ E] [CompleteSpace E]
lemma last_strong (i : ℕ) (y : E) :
    (C.finite D i).f (C.iteratePt D i)+⟪C.gradAt D i,y-C.iteratePt D i⟫+
      κ.p/2*‖y-C.iteratePt D i‖^2 ≤ (C.finite D i).f y := by
  have hv := (C.cutTail D i).trace.at_score_min
    ((C.cutTail D i).vertex (le_refl i)) ((C.cutTail D i).contact (le_refl i))
  have hv' : (C.finite D i).f (C.iteratePt D i) =
      (r^i)^2/(2*κ.a)+‖C.gradAt D i‖^2/2 := hv.2
  rw [hv']
  exact (C.cutTail D i).trace.strong_at (C.cut_strong D i) y

#print axioms last_strong
end Pattern
end PL01.Family
