import Family.DEpi
/-! Controlling the full zero set of a closed midpoint hull. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}

variable {K : Set (E × ℝ)} {u : E × ℝ} {d : ℝ}

omit [CompleteSpace E] in
lemma close_support (h : Support K 0 u g) : Support (closure K) 0 u g := by
  have h' : K ⊆ {v | u.2+⟪g+(0:ℝ) • u.1,v.1-u.1⟫ ≤ v.2} := h
  exact fun _ hv => closure_minimal h' (isClosed_le (by fun_prop) (by fun_prop)) hv

omit [CompleteSpace E] in
lemma controls (ha : 0 < a) (hw : ‖w‖=1)
    {ι : Type*} {d : ι → Site E} {X : ι → ℝ → E}
    (H : Walks a 0 d X) (hside : ∀ i, ⟪w,X i 0-z⟫ ≤ 0) {v : E}
    (hv : (v,0) ∈ closure {r | MidGen (bundle 0 d X) r}) :
    ⟪w,v-z⟫ ≤ 0 := by
  by_contra! h
  let l := a*⟪w,v-z⟫
  have hl : 0 < l := mul_pos ha h
  have h' : Support (bundle 0 d X) 0 (z,-l^2/(2*a)) (l • w) := by
    rintro _ ⟨i,s,hs,rfl⟩
    have hr := H.travel i s hs 0 (left_mem_Icc.mpr zero_le_one)
    rw [sub_zero,abs_of_nonneg hs.1] at hr
    have hi := (real_inner_le_norm w (X i s-X i 0)).trans
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    rw [hw,one_mul,inner_sub_right] at hi
    have hj := hside i
    rw [inner_sub_right] at hj
    have hh : ⟪w,X i s-z⟫ ≤ s*(d i).radius a := by
      rw [inner_sub_right]
      linarith only [hi,hj]
    simp only [node,zero_div,zero_mul,add_zero,zero_smul,real_inner_smul_left]
    rw [←price_eq ha (H.nn i)]
    have he := mul_le_mul_of_nonneg_left hh hl.le
    field_simp
    nlinarith only [sq_nonneg (l-a*s*(d i).radius a),mul_le_mul_of_nonneg_left he ha.le]
  have hi := close_support (MidGen.contact h') (v,0) hv
  simp only [zero_smul,add_zero,real_inner_smul_left] at hi
  unfold l at hi
  field_simp at hi
  linarith only [hi,mul_pos ha (sq_pos_of_pos h)]

def top (y g : E) (a : ℝ) : Site E :=
  ⟨y+g,1/(2*a)+‖g‖^2/2,g⟩

def floorPt (z : E) : Site E := ⟨z,0,0⟩

def layout (y z : E) (D : ℝ → E) : Bool → ℝ → E
  | false,t => y-D t
  | true,_ => z

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma top_rest (y g : E) (a : ℝ) : (top y g a).rest=1/(2*a) :=
  add_sub_cancel_right _ _

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
lemma floor_rest (z : E) : (floorPt z).rest=0 := by simp [Site.rest,floorPt]

omit [CompleteSpace E] in
lemma paths (ha : 0 < a) {D : ℝ → E} (H : Tail g a (1/a) D)
    (he : 1/(2*a) ≤ ⟪g,y-z⟫) :
    Walks a 0 (sites (top y g a) (floorPt z)) (layout y z D) := by
  have hr : (top y g a).radius a=1/a := by
    rw [Site.radius,top_rest,show 2*(1/(2*a))/a=(1/a)^2 by ring,sqrt_sq (by positivity)]
  refine ⟨?_,?_,?_,?_,by norm_num⟩
  · rintro (_|_) <;> simp only [sites,top_rest,floor_rest] <;> positivity
  · rintro (_|_) <;> simp [sites,layout,top,floorPt,Site.y,H.last]
  · rintro (_|_) t ht s hs
    · simp only [layout,sites,hr,sub_sub_sub_cancel_left,norm_sub_rev (D s) (D t)]
      exact H.speed t ht s hs
    simp only [layout,sub_self,norm_zero]
    exact mul_nonneg (abs_nonneg _) (Site.radius_nn _ _)
  rintro (_|_) t ht (_|_)
  · simp only [Site.test,sites,layout,Site.y,top,
      zero_div,zero_mul,sub_zero,inner_sub_right,Site.rest,add_sub_cancel_right]
    have hi := H.own t ht
    rw [show a*(1/a)*(1/a)/2=1/(2*a) by field_simp] at hi
    linarith only [hi]
  · simp [Site.test,sites,layout,floorPt,top,Site.rest]
    positivity
  · simp [Site.test,sites,layout,top,Site.y,inner_sub_right,Site.rest,floorPt]
    rw [inner_sub_right,show 1/(2*a)=a⁻¹*2⁻¹ by ring] at he
    linarith only [he]
  simp [Site.test,sites,layout,floorPt,Site.rest]

/-- Realization with an extra optimizer and a certified outward normal. -/
theorem realize (ha : 0 < a) {D : ℝ → E} (H : Tail g a (1/a) D)
    (he : 1/(2*a) ≤ ⟪g,y-z⟫) (hw : ‖w‖=1) (hside : ⟪w,y-D 0-z⟫ ≤ 0) :
    ∃ K : Set (E × ℝ), Body a K ∧ upwards K=K ∧
      (z,0) ∈ K ∧ (∀ v, (v,0) ∈ K → ⟪w,v-z⟫ ≤ 0) ∧
      (y,1/(2*a)) ∈ K ∧ Support K 0 (y,1/(2*a)) g := by
  let d := sites (top y g a) (floorPt z)
  let X := layout y z D
  let A := {v | MidGen (bundle 0 d X) v}
  have hX : Walks a 0 d X := paths ha H he
  have hs : 0 ≤ a+0 := by linarith
  have h : Rules a 0 (range d) A := (hX.sprouts ha le_rfl hs false).complete ha le_rfl hs
  have hB := completed ha (range_nonempty d) h
  have hy : top y g a ∈ range d := ⟨false,rfl⟩
  have hz : floorPt z ∈ range d := ⟨true,rfl⟩
  have eq : (top y g a).lift 0=(y,1/(2*a)) := by
    simp [Site.lift,Site.y,Site.rest,top]
  have ez : (floorPt z).lift 0=(z,0) := by
    simp [Site.lift,Site.y,Site.rest,floorPt]
  refine ⟨upwards (closure A),up_body hB,up_up,subset_up (subset_closure
    (show (z,0) ∈ A by rw [←ez];exact h.first _ hz)),?_,subset_up (subset_closure
    (show (y,1/(2*a)) ∈ A by rw [←eq];exact h.first _ hy)),?_⟩
  · rintro v ⟨s,hs,hl⟩
    have ee : s=0 := le_antisymm hl (hB.nn _ hs)
    rw [ee] at hs
    apply controls ha hw hX _ hs
    rintro (_|_)
    · exact hside
    simp [X,layout]
  apply up_support
  apply close_support
  rw [←eq]
  exact h.contact _ hy
