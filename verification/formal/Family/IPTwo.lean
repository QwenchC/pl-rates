import Family.IPTurn
/-! A necessary and sufficient test with two scalar arc integrals. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace PairTest
open intervalIntegral

variable {a : ℝ} {x y : Site E}

def test (a : ℝ) (x y : Site E) : Prop :=
  let R := x.radius a
  let b := a*R
  let v := profile x.g y.g b
  0 ≤ x.rest ∧ b ≤ ‖x.g‖ ∧
    ∃ q, Turn v b q ∧ y.test 0 x.y ≤ budget v b R q

structure Motion (a : ℝ) (x y : Site E) (D : ℝ → E) : Prop where
  tip : D 1=0
  short : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖D s-D t‖ ≤ |s-t| * x.radius a
  own : ∀ t ∈ Icc (0:ℝ) 1, x.rest*(1-t^2) ≤ ⟪x.g,D t⟫
  other : ∀ t ∈ Icc (0:ℝ) 1, y.test 0 x.y ≤ x.rest*t^2 + ⟪y.g,D t⟫

omit [CompleteSpace E] in
lemma profile_cont (g w : E) (b : ℝ) : Continuous (profile g w b) := by
  unfold profile rate height ordinate
  fun_prop

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma price_eq (ha : 0 < a) (hx : 0 ≤ x.rest) :
    a*x.radius a*x.radius a/2=x.rest := by
  rw [mul_assoc,← pow_two]
  exact Site.height ha hx

omit [CompleteSpace E] in
theorem forward (ha : 0 < a) (hx : 0 ≤ x.rest) (hp : a*x.radius a ≤ ‖x.g‖)
    {D : ℝ → E} (h : Motion a x y D) : test a x y := by
  let R := x.radius a
  let b := a*R
  let v := profile x.g y.g b
  obtain ⟨q,hq⟩ := turn_exists b (profile_cont x.g y.g b)
  refine ⟨hx,hp,q,hq,?_⟩
  have hr : 0 ≤ R := Site.radius_nn x a
  have he : b*R/2=x.rest := price_eq ha hx
  have hb : ⟪y.g,D q⟫ ≤ R * ∫ r in q..1, v r := by
    rcases hr.eq_or_lt with hr0|hrp
    · have hd := h.short q hq.cell 1 (right_mem_Icc.mpr zero_le_one)
      rw [h.tip,sub_zero,show x.radius a=0 from hr0.symm,mul_zero] at hd
      rw [norm_eq_zero.mp (le_antisymm hd (norm_nonneg _)),inner_zero_right,←hr0,zero_mul]
    have hbp : 0 < b := mul_pos ha hrp
    obtain ⟨U,hU⟩ := velocity hbp hp y.g
    exact extremal hU hbp hr h.tip h.short (by rw [he];exact h.own) q hq.cell
  change y.test 0 x.y ≤ q^2*(b*R/2)+R*(∫ r in q..1, v r)
  rw [he]
  linarith only [h.other q hq.cell,hb]

theorem backward (ha : 0 < a) (h : test a x y) : ∃ D, Motion a x y D := by
  let R := x.radius a
  let b := a*R
  let v := profile x.g y.g b
  obtain ⟨hx,hp,q,hq,hy⟩ := h
  have hr : 0 ≤ R := Site.radius_nn x a
  have he : b*R/2=x.rest := price_eq ha hx
  rcases hr.eq_or_lt with hr0|hrp
  · change y.test 0 x.y ≤ budget v b R q at hy
    rw [budget,←hr0,mul_zero,zero_div,mul_zero,zero_mul,add_zero] at hy
    have hrz : x.radius a=0 := hr0.symm
    have hex : x.rest=0 := by rw [←he,←hr0,mul_zero,zero_div]
    exact ⟨fun _ => 0,rfl,by simp [hrz],by simp [hex],by simp [hex,hy]⟩
  have hbp : 0 < b := mul_pos ha hrp
  obtain ⟨U,hU⟩ := velocity hbp hp y.g
  refine ⟨disp R U,by simp [disp],fun _ hs _ ht => disp_short hU hr hs ht,?_,?_⟩
  · intro t ht
    rw [←he]
    exact disp_own hU hr ht
  · intro t ht
    have hh := hy.trans (hq.min hbp hr (anti hU hbp.le) (continuous_v hU) ht)
    change y.test 0 x.y ≤ budget v b R t at hh
    rw [budget,he,mul_comm (t^2)] at hh
    rw [disp_second hU]
    exact hh

omit [CompleteSpace E] in
lemma translate (x y : Site E) (z : E) :
    y.test 0 x.y - ⟪y.g,x.y-z⟫ = y.test 0 z := by
  simp only [Site.test,inner_sub_right,zero_div,zero_mul]
  ring

omit [CompleteSpace E] in
lemma from_path {ι : Type*} {d : ι → Site E} {X : ι → ℝ → E} (H : Walks a 0 d X)
    (i j : ι) : Motion a (d i) (d j) (fun t => (d i).y-X i t) := by
  have he (k : ι) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (d k).test 0 (d i).y-⟪(d k).g,(d i).y-X i t⟫ ≤ t^2*(d i).rest := by
    rw [translate]
    exact H.test i t ht k
  refine ⟨by rw [H.tip,sub_self],?_,?_,?_⟩
  · intro s hs t ht
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact H.travel i s hs t ht
  · intro t ht
    have hh := he i t ht
    simp only [Site.test,sub_self,inner_zero_right,zero_div,zero_mul] at hh
    linarith only [hh]
  · intro t ht
    linarith only [he j t ht]

def sites (x y : Site E) : Bool → Site E
  | false => x
  | true => y

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma sites_range (x y : Site E) : range (sites x y) = {x,y} := by
  ext z
  constructor
  · rintro ⟨(_|_),rfl⟩ <;> simp [sites]
  · rintro (rfl|hz)
    · exact ⟨false,rfl⟩
    exact ⟨true,(mem_singleton_iff.mp hz).symm⟩

lemma both (ha : 0 < a) (h : test a x y) (k : test a y x) :
    ∃ X, Walks a 0 (sites x y) X := by
  obtain ⟨D,hD⟩ := backward ha h
  obtain ⟨C,hC⟩ := backward ha k
  let d := sites x y
  let step : Bool → ℝ → E := fun i => if i then C else D
  have hm (i : Bool) : Motion a (d i) (d (!i)) (step i) := by
    cases i
    · exact hD
    · exact hC
  refine ⟨fun i t => (d i).y-step i t,?_,?_,?_,?_,by norm_num⟩
  · rintro (_|_)
    · exact h.1
    · exact k.1
  · intro i
    rw [(hm i).tip,sub_zero]
  · intro i t ht s hs
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact (hm i).short t ht s hs
  · intro i t ht j
    change (d j).test 0 _ ≤ _ * (d i).rest
    rw [←translate (d i),sub_sub_cancel]
    have e : j=i ∨ j=(!i) := by cases j <;> cases i <;> simp
    rcases e with rfl|e
    · simp only [Site.test,sub_self,inner_zero_right,zero_div,zero_mul]
      linarith only [(hm j).own t ht]
    rw [e]
    linarith only [(hm i).other t ht]

lemma pl_cap {F : Smooth E} {S : Set (Site E)} (ha : 0 < a)
    (H : Realizes F (a/(1+a)) 0 S) (hs : x ∈ S) (hx : 0 ≤ x.rest) :
    a*x.radius a ≤ ‖x.g‖ := by
  have hp := H.2.1 x.x
  rw [(H.2.2.2 x hs).1,(H.2.2.2 x hs).2] at hp
  field_simp at hp
  have he := price_eq ha hx
  unfold Site.rest at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [hp,congrArg (fun u => a*u) he]

theorem two (ha : 0 < a) (x y : Site E) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) 0 {x,y}) ↔
    test a x y ∧ test a y x := by
  have hw := walks_iff ha le_rfl (by linarith : 0 ≤ a+0) (sites x y)
  rw [neg_zero,zero_div,sites_range] at hw
  refine ⟨fun ⟨F,h⟩ => ?_,fun ⟨t,u⟩ => hw.mpr (both ha t u)⟩
  obtain ⟨X,H⟩ := hw.mp ⟨F,h⟩
  have ht (i j : Bool) : test a (sites x y i) (sites x y j) := by
    apply forward ha (H.nn i) _ (from_path H i j)
    apply pl_cap ha h _ (H.nn i)
    rw [←sites_range]
    exact mem_range_self _
  exact ⟨ht false true,ht true false⟩

theorem normalized {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x y : Site E) :
    (∃ F : Smooth E, Realizes F p 0 {x,y}) ↔
    test (p/(1-p)) x y ∧ test (p/(1-p)) y x := by
  have hh := sub_pos.mpr hp'
  have h := two (div_pos hp hh) x y
  rwa [show p/(1-p)/(1+p/(1-p))=p by field_simp;ring] at h
