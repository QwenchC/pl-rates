import Family.IPArity
/-! Removing any one of the non-anchor samples restores global interpolation. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace Arity
variable {ι : Type*} [Fintype ι] {a b c l ℓ : ℝ}

structure Weights (a l b c : ℝ) : Prop where
  ha : 0 < a
  hl : 0 < l
  gap : l < a
  unit : c^2+b^2=1
  curve : a-2*a*b^2=l

lemma weights {a l : ℝ} (hl : 0 < l) (ha : l < a) :
    ∃ b c : ℝ, Weights a l b c := by
  have hp := hl.trans ha
  refine ⟨√((a-l)/(2*a)),√((a+l)/(2*a)),hp,hl,ha,?_,?_⟩
  · rw [sq_sqrt (by positivity),sq_sqrt (div_nonneg (sub_nonneg.mpr ha.le) (by positivity))]
    field_simp
    ring
  rw [sq_sqrt (div_nonneg (sub_nonneg.mpr ha.le) (by positivity))]
  field_simp
  ring

lemma Weights.short (h : Weights a l b c) : c^2 < 1 := by
  have hn : 0 < a*b^2 := by linarith only [h.curve,h.gap]
  nlinarith only [hn,h.unit,h.ha]

namespace Frame
variable (P : Frame ι E)
omit [CompleteSpace E]

def path (b c : ℝ) (j : ι) (t : ℝ) :=
  (-c*(1-t)) • P.w + (b*t*(1-t)) • P.e j

omit [Fintype ι] in
lemma path_zero (b c : ℝ) (j : ι) : P.path b c j 0=P.endPt c := by simp [path,endPt]
omit [Fintype ι] in
lemma path_one (b c : ℝ) (j : ι) : P.path b c j 1=0 := by simp [path]

omit [Fintype ι] in
lemma path_lip (h : Weights a l b c) (j : ι) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : ‖P.path b c j u-P.path b c j v‖ ≤ |u-v| := by
  have h1 : (1-(u+v))^2 ≤ 1 := by
    nlinarith only [mul_nonneg (add_nonneg hu.1 hv.1)
      (add_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hv.2))]
  have he : P.path b c j u-P.path b c j v =
      (c*(u-v)) • P.w + (b*(u-v)*(1-(u+v))) • P.e j := by
    unfold path
    module
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [he,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,P.perp,
    norm_smul,norm_smul,P.nw,P.ne,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_one,mul_one,sq_abs,sq_abs,sq_abs]
  linarith only [congrArg (fun z => z*(u-v)^2) h.unit,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg (b*(u-v)))]

lemma support (h : Weights a l b c) {i j : ι} (hne : i ≠ j) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    (P.datum a b c i).test (-l) (P.path b c j t) ≤ t^2*(a/2) := by
  have h1 := P.path_lip h j ht (right_mem_Icc.mpr zero_le_one)
  rw [path_one,sub_zero,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
  have he : ⟪P.normal a b c i,P.path b c j t⟫ =
      (-c*(1-t))*(a*c)+(b*t*(1-t))*(-(a*b)) := by
    rw [path,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      P.along_w,P.along_e hne]
  have hz : (P.datum a b c i).y=0 := sub_self _
  rw [Site.test,hz,sub_zero,datum,knot_rest]
  change a/2+⟪P.normal a b c i,P.path b c j t⟫- _ ≤ _
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h1 2) h.hl.le,
    congrArg (fun z => z*((1-t)^2)) h.curve,congrArg (fun z => z*(1-t)*a) h.unit]

omit [Fintype ι] in
lemma pin_support (h : Weights a l b c) (j : ι) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) :
    (pin (P.endPt c)).test (-l) (P.path b c j t) ≤ t^2*(a/2) := by
  have h1 := P.path_lip h j ht (left_mem_Icc.mpr zero_le_one)
  rw [path_zero,sub_zero,abs_of_nonneg ht.1] at h1
  rw [Site.test,pin_rest]
  simp only [pin,Site.y,sub_zero,inner_zero_left]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h1 2) h.hl.le,
    mul_le_mul_of_nonneg_right h.gap.le (sq_nonneg t)]

def subsetData (a b c : ℝ) (j : ι) : Option {i : ι // i ≠ j} → Site E
  | none => pin (P.endPt c)
  | some i => P.datum a b c i.val

def route (b c : ℝ) (j : ι) : Option {i : ι // i ≠ j} → ℝ → E
  | none => fun _ => P.endPt c
  | some _ => P.path b c j

lemma subset_walk (h : Weights a l b c) (j : ι) :
    Walks a (-l) (P.subsetData a b c j) (P.route b c j) := by
  have ha := h.ha
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro (_|i)
    · rw [subsetData,pin_rest]
    · rw [subsetData,datum,knot_rest];positivity
  · rintro (_|i)
    · simp [subsetData,route,pin,Site.y]
    simp [subsetData,route,path_one,datum,knot,Site.y]
  · rintro (_|i) u hu v hv
    · simp [route,subsetData,Site.radius,pin_rest]
    rw [route,subsetData,datum,Site.radius,knot_rest,show 2*(a/2)/a=1 by field_simp,
      sqrt_one,mul_one]
    exact P.path_lip h j hu hv
  · have hh (k : Option {i : ι // i ≠ j}) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
        (P.subsetData a b c j k).test (-l) (P.path b c j t) ≤ t^2*(a/2) := by
      cases k with
      | none => exact P.pin_support h j ht
      | some k => exact P.support h k.property ht
    rintro (_|i) t ht k
    · have h0 := hh k (left_mem_Icc.mpr zero_le_one)
      simpa [path_zero,route,subsetData,pin_rest] using h0
    rw [route,subsetData,datum,knot_rest]
    exact hh k ht
  · rintro _ (_|i) (_|k) <;> simp [route,path_zero]

end Frame

/-- Removing any one indexed normal suffices. All these
interpolants can be required to have a unique, prescribed minimum. -/
theorem missing (P : Frame ι E) (h : Weights a l b c) (j : ι) (hl : ℓ ≤ l/(1+l)) :
    ∃ F : Smooth E, Realizes F (a/(1+a)) ℓ
      (insert (pin (P.endPt c)) (P.datum a b c '' {i | i ≠ j})) ∧
      ∀ z : E, F.f z=0 → z=P.endPt c := by
  obtain ⟨F,hlo,hp,hg,he⟩ :=
    (P.subset_walk h j).sufficient h.ha (neg_nonpos.mpr h.hl.le)
      (by linarith only [h.gap])
  rw [neg_neg,sub_neg_eq_add] at hlo
  have hpin := he _ (mem_range_self none)
  change F.f (P.endPt c)=0 ∧ F.g (P.endPt c)=0 at hpin
  refine ⟨F,⟨?_,hp,hg,?_⟩,?_⟩
  · intro x y
    linarith only [hlo x y,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y-x‖)]
  · rintro s (rfl|⟨i,hi,rfl⟩)
    · exact hpin
    exact he _ (mem_range_self (some (⟨i,hi⟩ : {i : ι // i ≠ j})))
  · intro z hz
    have h1 := hlo (P.endPt c) z
    rw [hpin.1,hpin.2,inner_zero_left,hz,zero_add,zero_add] at h1
    have hp1 := h.hl
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      have hh := nonpos_of_mul_nonpos_right h1 (by positivity)
      nlinarith [norm_nonneg (z-P.endPt c)]))

lemma strengthen {p ℓ : ℝ} (hp : 0 < p) (hp' : p < 1) (hl : ℓ < p) :
    ∃ a l : ℝ, 0 < l ∧ l < a ∧ p=a/(1+a) ∧ ℓ < l/(1+l) := by
  let s := (max ℓ 0+p)/2
  have h1 : max ℓ 0 < p := max_lt hl hp
  have h2 : ℓ < s := by unfold s;linarith [le_max_left ℓ (0:ℝ)]
  have h3 : 0 < s := by unfold s;linarith [le_max_right ℓ (0:ℝ)]
  have h4 : s < p := by unfold s;linarith
  have h5 := sub_pos.mpr hp'
  have h6 := sub_pos.mpr (h4.trans hp')
  refine ⟨p/(1-p),s/(1-s),div_pos h3 h6,?_,?_,?_⟩
  · rw [div_lt_div_iff₀ h6 h5];linarith
  · field_simp
    ring
  rwa [show s/(1-s)/(1+s/(1-s))=s by field_simp;ring]

/-- For each k there are k+1 queries plus a known optimizer, such that
every proper indexed subfamily with the optimizer is feasible, whereas
the full family is infeasible in every isometric enlargement. -/
theorem arbitrary_arity {p ℓ : ℝ} (hp : 0 < p) (hp' : p < 1) (hl : ℓ < p) (k : ℕ) :
    ∃ (d : Fin (k+1) → Site (Coord (Fin (k+1)))) (w : Coord (Fin (k+1))),
      (∀ H : Host (Coord (Fin (k+1))), ¬ ∃ F : Smooth H.V,
        Realizes F p ℓ (range (H.post ∘ d))) ∧
      ∀ J : Set (Fin (k+1)), J ≠ univ →
        ∃ F : Smooth (Coord (Fin (k+1))), Realizes F p ℓ (insert (pin w) (d '' J)) ∧
          ∀ z, F.f z=0 → z=w := by
  obtain ⟨a,l,hl',hla,ha,hle⟩ := strengthen hp hp' hl
  obtain ⟨b,c,h⟩ := weights hl' hla
  let P := frame (Fin (k+1))
  refine ⟨P.datum a b c,P.endPt c,?_,?_⟩
  · intro H
    rw [ha]
    exact P.impossible h.ha (hl.trans hp') h.short b H
  · intro J hJ
    obtain ⟨j,hj⟩ := Set.nonempty_compl.mpr hJ
    obtain ⟨F,⟨h0,h1,h2,h3⟩,hz⟩ := missing P h j hle.le
    rw [ha]
    refine ⟨F,⟨h0,h1,h2,?_⟩,hz⟩
    intro s hs
    apply h3
    exact insert_subset_insert (image_mono
      (show J ⊆ {i | i ≠ j} from fun i hi h => hj (h ▸ hi))) hs
