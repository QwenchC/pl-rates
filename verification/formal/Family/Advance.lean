import Family.Bend
/-! One segment for every step in the closed short interval, with compatible tangent directions. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Schedule
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {U V : Set E} {x y b e : E} {α c w d r h : ℝ} {l : List ℝ}

def Short (κ : Param) (h : ℝ) := 0 ≤ h ∧ h ≤ 1+critical κ 0

def cosine (κ : Param) (h : ℝ) :=
  if h ≤ 1 then 1 else cos (angle κ 0 (lowSolve κ (h-1)))

lemma short_spec (κ : Param) (hd : 0 < d) (hd' : d ≤ critical κ 0) :
    ∃ C : Pattern κ d (factor κ (1+d)), C.z=0 ∧ cosine κ (1+d)=cos (angle κ C.z C.v) := by
  obtain ⟨hv,he⟩ := lowSolve_spec κ hd hd'
  rw [cosine,ite_eq_right (by linarith : ¬1+d ≤ 1),add_sub_cancel_left,factor_low κ hd hd']
  generalize lowSolve κ d = v at hv he ⊢
  rw [← he]
  exact ⟨shortArc κ hv.1 hv.2,rfl,rfl⟩

lemma cos_range (H : Short κ h) : cosine κ h ∈ Icc (level κ) 1 := by
  rcases le_or_gt h 1 with ht|ht
  · rw [cosine,ite_eq_left ht]
    exact right_mem_Icc.mpr (level_lt κ).le
  obtain ⟨C,hz,he⟩ := short_spec κ (sub_pos.mpr ht) (by linarith only [H.2])
  conv_lhs at he => rw [add_sub_cancel]
  have h0 : C.turn=angle κ C.z C.v := by
    rw [Pattern.turn,hz,arctan_zero,sub_zero]
  rw [he,← h0]
  exact ⟨max_le (Real.cos_nonneg_of_mem_Icc ⟨by linarith only [C.turn_pos,Real.pi_pos],C.turn_lt.le⟩)
    C.cosine,Real.cos_le_one _⟩

lemma short_gain (κ : Param) (hh : 0 ≤ h) (hh' : h ≤ 1) : gain κ h=(1-κ.p*h)^2 := by
  rw [gain]
  split_ifs with th
  · rw [le_antisymm th hh];ring
  rw [factor,ite_eq_left hh'];rfl

variable {a : Knot E}

lemma advance (P : Patch (level κ) V b) (H : Short κ h)
    (hx : a.t ∈ V) (hy : y ∈ V) (hw : 0 < a.w) (hdot : ⟪a.t,y⟫=cosine κ h)
    (hf : Forward V (a.t-cosine κ h • y)) : Transition κ (fan V) a h y := by
  rcases le_or_gt h 1 with ht|ht
  · rw [cosine,ite_eq_left ht] at hdot
    have hyx : a.t=y := by
      apply sub_eq_zero.mp
      rw [← norm_eq_zero]
      apply (sq_eq_sq₀ (norm_nonneg _) (le_refl (0:ℝ))).mp
      rw [norm_sub_sq_real,hdot,P.unit _ hx,P.unit _ hy];ring
    have hr : 0 < 1-κ.p*h := by
      linarith only [κ.pl_lt,mul_le_mul_of_nonneg_left ht κ.pl_pos.le]
    have hr' : 1-κ.p*h ≤ 1 := sub_le_self _ (mul_nonneg κ.pl_pos.le H.1)
    obtain ⟨K,hK⟩ := Knot.straight P.sector (P.mem_fan hx) hw hr'
    refine ⟨a.endLine κ (1-κ.p*h),K,hyx,mul_pos hr hw,hK,a.line_step κ h,?_⟩
    rw [Knot.value_eq (a.endLine κ (1-κ.p*h)) κ (P.unit _ hx),Knot.value_eq a κ (P.unit _ hx),short_gain κ H.1 ht]
    change ((1-κ.p*h)*a.w)^2*_ = _
    ring
  obtain ⟨C,hz,he⟩ := short_spec κ (sub_pos.mpr ht) (by linarith only [H.2])
  conv_lhs at he => rw [add_sub_cancel]
  rw [he] at hdot hf
  have hh : gain κ (1+(h-1))=factor κ (1+(h-1))^2 := by
    rw [add_sub_cancel,gain,ite_eq_right (by linarith : ¬h ≤ 0)]
  have ht' := bend P C hz hh hx hy hw hdot hf
  rwa [add_sub_cancel] at ht'

#print axioms advance
end PL01.Family.Schedule
