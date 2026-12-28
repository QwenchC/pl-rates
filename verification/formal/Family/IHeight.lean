import Family.IBox
/-! Exact height thresholds and preservation of all old oracle answers. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

namespace Ill
open Module Submodule
variable {ε κ H s t z : ℝ} {Y e x v : E} {S : Set (E × ℝ)} {u : E × ℝ}
variable {y : ℝ}

def req (κ y : ℝ) := (1+κ)*y

def threshold (κ y : ℝ) := κ*y^2/2

def floorVal (κ y : ℝ) := (1+κ)*y^2/2

omit [CompleteSpace E] in
lemma cost_split (he : ‖e‖=1) (ho : ⟪e,u.1⟫=0) (hx : ⟪e,x⟫=0) :
    cost 0 x (u.1+z • e,u.2)=cost 0 x u+z^2/2 := by
  simp only [cost,energy,zero_div,zero_mul,sub_zero]
  rw [←sub_sub,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs,
    real_inner_smul_right,real_inner_comm,inner_sub_right,hx,ho]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma complete_sq (hk : 0 < κ) (hz : (req κ y-z)^2 ≤ 2*κ*u.2) :
    floorVal κ y+(1+κ)*(z-y)^2/(2*κ) ≤ u.2+z^2/2 := by
  unfold req at hz
  unfold floorVal
  field_simp
  linarith only [hz]

structure Stage (ε H : ℝ) (Y : E) (S : Set (E × ℝ)) : Prop extends Cell ε H Y S where
  strict : 0 < ε

namespace Stage
variable (D : Stage ε H Y S)

include D in
omit [CompleteSpace E] in
theorem lifted : Bundle ε 0 Y S := D.toCell.bundle D.strict

omit [CompleteSpace E] in
lemma axis (B : Cell ε H Y S) (he : ‖e‖=1) (hk : 0 < κ)
    (ho : ∀ u ∈ S, ⟪e,u.1⟫=0) (y : ℝ) :
    Stage (ε+κ) H (Y+req κ y • e) (addAxis S e κ (req κ y)) :=
  ⟨added B he hk _ ho,add_pos_of_nonneg_of_pos B.pos hk⟩

variable (he : ‖e‖=1) (hk : 0 < κ)
    (ho : ∀ u ∈ S, ⟪e,u.1⟫=0)

include he hk ho

lemma answer (B : Cell ε H Y S) (hx : ⟪e,x⟫=0) :
    floorVal κ y ≤ (axis B he hk ho y).lifted.fn.f x := by
  let G := (axis B he hk ho y).lifted
  have hm : G.fn.f x = cost 0 x (G.model.pt x) := rfl
  rw [hm]
  obtain ⟨u,hu,z,hz,hpt⟩ := (show G.model.pt x ∈ addAxis S e κ (req κ y) from G.model.mem x)
  rw [←hpt,cost_split he (ho u hu) hx]
  have h := complete_sq hk hz
  have h1 : 0 ≤ (1+κ)*(z-y)^2/(2*κ) := by positivity
  simp only [cost,energy,zero_div,zero_mul,sub_zero]
  linarith only [h,h1,sq_nonneg ‖x-u.1‖]

omit [CompleteSpace E] in
lemma pinned (B : Cell ε H Y S) (hh : threshold κ y ≤ H) (hx : ⟪e,x⟫=0) :
    threshold κ y ≤ ((axis B he hk ho y).lifted.model.pt x).2 := by
  let G := (axis B he hk ho y).lifted
  obtain ⟨u,hu,z,hz,hpt⟩ := (show G.model.pt x ∈ addAxis S e κ (req κ y) from G.model.mem x)
  change threshold κ y ≤ (G.model.pt x).2
  rw [←hpt]
  dsimp only
  by_contra! hl
  have h1 : (u.1+y • e,threshold κ y) ∈ G.model.S :=
    ⟨_,B.raise u hu _ hl.le hh,y,by simp only [req,threshold];apply le_of_eq;ring,rfl⟩
  have h2 := isMinOn_iff.mp (G.model.minimal x) _ h1
  rw [show G.model.m=0 by rfl,←hpt,cost_split he (ho u hu) hx,cost_split (u:=(u.1,threshold κ y)) he (ho u hu) hx] at h2
  have h3 : z ≠ y := by
    rintro rfl
    have hh' := mul_lt_mul_of_pos_left hl hk
    unfold threshold at hh'
    unfold req at hz
    linarith only [hh',hz]
  have h4 := sq_pos_of_ne_zero (sub_ne_zero.mpr h3)
  have h5 : 0 < (1+κ)*(z-y)^2/(2*κ) := by positivity
  have h6 := complete_sq hk hz
  simp only [cost,energy,zero_div,zero_mul,sub_zero,threshold] at h2
  unfold floorVal at h6
  linarith only [h2,h5,h6]

lemma origin (B : Cell ε H (0:E) S) (hh : threshold κ y ≤ H) :
    (axis B he hk ho y).lifted.fn.f 0=floorVal κ y := by
  refine le_antisymm ?_ (answer he hk ho B (inner_zero_right _))
  let G := (axis B he hk ho y).lifted
  have h : ((0:E)+y • e, threshold κ y) ∈ G.model.S :=
    ⟨_,B.raise (0,0) B.tip _ (by change 0 ≤ threshold κ y;unfold threshold;positivity) hh,y,by
      simp only [req,threshold];apply le_of_eq;ring,rfl⟩
  change cost 0 0 (G.model.pt 0) ≤ _
  refine (isMinOn_iff.mp (G.model.minimal 0) _ h).trans (le_of_eq ?_)
  rw [show G.model.m=0 by rfl]
  simp [cost,energy,threshold,norm_smul,he,floorVal]
  ring

lemma same (D : Stage ε H Y S) (hx : ⟪e,x⟫=0)
    (ht : (req κ y)^2 ≤ 2*κ*(D.lifted.model.pt x).2) :
    response (axis D.toCell he hk ho y).lifted.fn x=response D.lifted.fn x ∧
    (axis D.toCell he hk ho y).lifted.model.pt x=D.lifted.model.pt x := by
  let u := D.lifted.model.pt x
  let v := D.lifted.fn.g x
  let G := (axis D.toCell he hk ho y).lifted
  have hm : u ∈ S := D.lifted.model.mem x
  have h : u ∈ G.model.S :=
    ⟨u,hm,0,by simpa only [sub_zero] using ht,by simp⟩
  have h1 : ⟪v,e⟫=0 := by
    change ⟪x-u.1,e⟫=0
    rw [real_inner_comm,inner_sub_right,hx,ho u hm,sub_zero]
  have h2 : Touch G.model.S u v := by
    intro t h'
    obtain ⟨w,hw,z,hz,rfl⟩ := (show t ∈ addAxis S e κ (req κ y) from h')
    have h3 : price v u ≤ price v w := D.lifted.support x _ hw
    simpa only [price,inner_add_right,real_inner_smul_right,h1,mul_zero,add_zero] using h3
  have h3 := G.model.hit x h (touch_support.mp h2)
  have h4 : response G.fn x=response D.lifted.fn x := Prod.ext h3.2 h3.1
  refine ⟨h4,?_⟩
  have hg : x-(G.model.pt x).1=x-u.1 := congrArg Prod.snd h4
  have ha := sub_right_inj.mp hg
  have hf : G.fn.f x=D.lifted.fn.f x := congrArg Prod.fst h4
  rw [G.val,D.lifted.val,ha] at hf
  exact Prod.ext ha (add_right_cancel hf)
