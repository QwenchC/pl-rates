import Family.IPCaps
/-! An obstruction from multiple samples with the same proximal image. -/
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

/-- All the non-anchor sites have a common upper quadratic. -/
def knot (a : ℝ) (g : E) : Site E := ⟨g,(a+‖g‖^2)/2,g⟩
def pin (w : E) : Site E := ⟨w,0,0⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma knot_rest (a : ℝ) (g : E) : (knot a g).rest=a/2 := by
  simp only [Site.rest,knot];ring

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma pin_rest (w : E) : (pin w).rest=0 := by simp [Site.rest,pin]

lemma clash [Nonempty ι] (ha : 0 < a) (hl : ℓ < 1)
    (g : ι → E) (x : E) (hx : ‖x‖^2 < a^2) (hs : (∑ i, (g i-x))=0) :
    ¬ ∃ F : Smooth E, Realizes F (a/(1+a)) ℓ (range (fun i => knot a (g i))) := by
  rintro ⟨F,hlo,hp,_,realize⟩
  have hh (i : ι) : a+‖g i‖^2=2*F.f (g i) ∧ F.g (g i)=g i := by
    have h := realize _ (mem_range_self i)
    simp only [knot] at h
    exact ⟨by linarith only [h.1],h.2⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have top : TopQuad F 0 a := by
    have h := upper_quad F (g i)
    rw [(hh i).2,sub_self,← (hh i).1,add_sub_cancel_right] at h
    exact h
  have bound (j : ι) :
      a+‖x‖^2-2*F.f x ≤ 2*⟪F.g x-x,g j-x⟫ := by
    have h := (le_abs_self _).trans (F.quadratic x (g j-x))
    rw [add_sub_cancel] at h
    have e := (hh j).1
    have hg : ‖g j‖^2=‖x‖^2+2*⟪x,g j-x⟫+‖g j-x‖^2 := by
      have h1 := norm_add_sq_real x (g j-x)
      rw [add_sub_cancel] at h1
      linarith
    rw [inner_sub_left]
    linarith only [h,e,hg]
  have low : a+‖x‖^2 ≤ 2*F.f x := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j)
    rw [← Finset.mul_sum,← inner_sum,hs,inner_zero_right,mul_zero,Finset.sum_const,
      nsmul_eq_mul] at h
    have hc : 0 < (Finset.univ : Finset ι).card := Finset.card_pos.mpr Finset.univ_nonempty
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (by positivity))
  have hi := hlo.major hl top x
  rw [sub_zero] at hi
  have he : F.g x=x := by
    have h : ‖F.g x-x‖^2/(1-ℓ) ≤ 0 := by linarith
    rw [div_le_iff₀ (sub_pos.mpr hl)] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (F.g x-x)]))
  have h := hp x
  rw [he] at h
  field_simp at h
  linarith only [h,hx,mul_le_mul_of_nonneg_left low ha.le]

structure Frame (ι : Type*) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  w : E
  e : ι → E
  nw : ‖w‖=1
  ne : ∀ j, ‖e j‖=1
  perp : ∀ j, ⟪w,e j⟫=0
  separate : ∀ i j, i ≠ j → ⟪e i,e j⟫=0

abbrev Coord (ι : Type*) [Fintype ι] := EuclideanSpace ℝ (Option ι)

def frame (ι : Type*) [Fintype ι] : Frame ι (Coord ι) := by
  classical
  refine ⟨EuclideanSpace.single none 1,fun j => EuclideanSpace.single (some j) 1,?_,?_,?_,?_⟩
  · simp
  · intro j;simp
  · intro j
    simp [EuclideanSpace.inner_single_left]
  · intro i j h
    simp [EuclideanSpace.inner_single_left,h]

namespace Frame
variable (P : Frame ι E)
omit [CompleteSpace E]

def center (a c : ℝ) := (a*c) • P.w
def normal (a b c : ℝ) (i : ι) :=
  P.center a c+(a*b) • ((Fintype.card ι:ℝ) • P.e i-∑ j, P.e j)
def endPt (c : ℝ) := -c • P.w
def datum (a b c : ℝ) (i : ι) := knot a (P.normal a b c i)

lemma sum_normals (a b c : ℝ) : (∑ i, (P.normal a b c i-P.center a c))=0 := by
  simp only [normal,add_sub_cancel_left]
  rw [← Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_const,← Finset.smul_sum,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,sub_self,smul_zero]

lemma along_w (i : ι) : ⟪P.normal a b c i,P.w⟫=a*c := by
  simp only [normal,center,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,P.nw,inner_sub_left,sum_inner]
  simp [fun j => (real_inner_comm (P.w) (P.e j)).trans (P.perp j)]

lemma along_e {i j : ι} (hne : i ≠ j) :
    ⟪P.normal a b c i,P.e j⟫=-(a*b) := by
  classical
  have hsum : ⟪∑ k, P.e k,P.e j⟫=1 := by
    rw [sum_inner,Finset.sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq,P.ne,one_pow]
    · exact fun k _ h => P.separate _ _ h
    · simp
  rw [normal,center,inner_add_left,real_inner_smul_left,P.perp,real_inner_smul_left,
    inner_sub_left,real_inner_smul_left,P.separate i j hne,hsum]
  ring

/-- A larger Hilbert space cannot repair the obstruction. -/
lemma impossible [Nonempty ι] (ha : 0 < a) (hl : ℓ < 1) (hc : c^2 < 1)
    (b : ℝ) (H : Host E) :
    ¬ ∃ F : Smooth H.V, Realizes F (a/(1+a)) ℓ (range (H.post ∘ P.datum a b c)) := by
  have hx : ‖H.send (P.center a c)‖^2 < a^2 := by
    rw [H.send.norm_map,center,norm_smul,P.nw,mul_one,Real.norm_eq_abs,sq_abs,mul_pow]
    nlinarith only [mul_pos (sq_pos_of_pos ha) (sub_pos.mpr hc)]
  have he : H.post ∘ P.datum a b c =
      fun i => knot a (H.send (P.normal a b c i)) := by
    ext i
    simp [Host.post,datum,knot]
  rw [he]
  apply clash ha hl _ _ hx
  simpa only [map_sum,map_sub,map_zero] using congrArg H.send (P.sum_normals a b c)
end Frame
