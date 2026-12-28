import Family.OCompact
/-! Shifting a lifted height in a single direction, with two-sided support bounds. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

variable {ε : ℝ}
structure Axis (E : Type*) [NormedAddCommGroup E] (ε : ℝ) where
  e : E
  G : ℝ
  size : ‖e‖ ≤ 1
  level : Level ε G

namespace Axis
variable (A : Axis E ε)
omit [CompleteSpace E]

def φ (x : E) := bump ε A.G ⟪A.e,x⟫
def grad (x : E) := slope ε A.G ⟪A.e,x⟫ • A.e
def rem (x y : E) := A.φ y-A.φ x-⟪A.grad x,y-x⟫

lemma cont : Continuous A.φ := A.level.continuous.comp (continuous_const.inner continuous_id)

lemma zero {x : E} (h : ⟪A.e,x⟫=0) : A.φ x=0 := by
  rw [φ,h,(origin _ _).1]

lemma zero_grad {x : E} (h : ⟪A.e,x⟫=0) : A.grad x=0 := by
  rw [grad,h,(origin _ _).2,zero_smul]

lemma gap_eq (x y : E) : A.rem x y=gap ε A.G ⟪A.e,x⟫ ⟪A.e,y⟫ := by
  rw [rem,grad,real_inner_smul_left,inner_sub_right,mul_comm]
  rfl

lemma rem_nn (x y : E) : 0 ≤ A.rem x y := by rw [A.gap_eq];exact A.level.nn _ _

lemma coord_le (x : E) : |⟪A.e,x⟫| ≤ ‖x‖ := by
  simpa using (abs_real_inner_le_norm A.e x).trans
    (mul_le_mul_of_nonneg_right A.size (norm_nonneg x))

lemma coord_dist (x y : E) : |⟪A.e,x⟫-⟪A.e,y⟫| ≤ ‖x-y‖ := by
  rw [←inner_sub_right];exact A.coord_le _

lemma rem_le (x y : E) : A.rem x y ≤ ‖y-x‖^2/(2*ε) := by
  rw [A.gap_eq]
  refine (A.level.top _ _).trans (div_le_div_of_nonneg_right ?_ (by linarith [A.level.pos]))
  have hh := pow_le_pow_left₀ (abs_nonneg _) (A.coord_dist y x) 2
  rwa [sq_abs] at hh

lemma lip (x y : E) : ‖A.grad x-A.grad y‖ ≤ ‖x-y‖/(2*ε) := by
  rw [grad,grad,←sub_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) A.size).trans ((A.level.lip _ _).trans ?_)
  exact div_le_div_of_nonneg_right (A.coord_dist x y) (by linarith [A.level.pos])

lemma supporting (x y : E) : A.φ x+⟪A.grad x,y-x⟫ ≤ A.φ y := by
  have h := A.rem_nn x y
  unfold rem at h
  linarith

lemma jensen (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    A.φ (a • x+b • y) ≤ a*A.φ x+b*A.φ y := by
  let z := a • x+b • y
  have hz : a • (x-z)+b • (y-z)=(0:E) := by
    rw [smul_sub,smul_sub,show a • x-a • z+(b • y-b • z)=z-(a • z+b • z) by unfold z;abel,
      ←add_smul,h,one_smul,sub_self]
  have he := congrArg (fun w => ⟪A.grad z,w⟫) hz
  simp only [inner_zero_right,inner_add_right,real_inner_smul_right] at he
  change A.φ z ≤ _
  linarith only [mul_le_mul_of_nonneg_left (A.supporting z x) ha,
    mul_le_mul_of_nonneg_left (A.supporting z y) hb,he,congrArg (fun t => t*A.φ z) h]

def down (u : E × ℝ) : E × ℝ := (u.1,u.2-A.φ u.1)
def up (u : E × ℝ) : E × ℝ := (u.1,u.2+A.φ u.1)
def core (S : Set (E × ℝ)) := convexHull ℝ (A.down '' S)
def extend (S : Set (E × ℝ)) := convexHull ℝ (A.up '' A.core S)

lemma down_up (u : E × ℝ) : A.down (A.up u)=u := by simp [down,up]
lemma up_down (u : E × ℝ) : A.up (A.down u)=u := by simp [down,up]

variable {S : Set (E × ℝ)} {u : E × ℝ}

lemma includes (h : u ∈ S) : u ∈ A.extend S :=
  subset_convexHull ℝ _ ⟨A.down u,subset_convexHull ℝ _ (mem_image_of_mem _ h),A.up_down _⟩

lemma compact [FiniteDimensional ℝ E] (hs : IsCompact S) : IsCompact (A.extend S) := by
  have hc := A.cont
  exact compact_hull ((compact_hull (hs.image (show Continuous A.down by unfold down;fun_prop))).image
    (show Continuous A.up by unfold up;fun_prop))

lemma shadow {K : Set E} (hk : Convex ℝ K) (h : ∀ v ∈ S, v.1 ∈ K)
    (hu : u ∈ A.extend S) : u.1 ∈ K := by
  have hh : Convex ℝ {v : E × ℝ | v.1 ∈ K} :=
    fun _ hx _ hy a b ha hb he => hk hx hy ha hb he
  refine convexHull_min ?_ hh hu
  rintro _ ⟨v,hv,rfl⟩
  change v.1 ∈ K
  refine convexHull_min ?_ hh hv
  rintro _ ⟨w,hw,rfl⟩
  exact h w hw

lemma project (hu : u ∈ A.extend S) : ∃ d : ℝ, (u.1,d) ∈ A.core S ∧ d ≤ (A.down u).2 := by
  apply hull_ind (P:=fun v : E × ℝ => ∃ d, (v.1,d) ∈ A.core S ∧ d ≤ (A.down v).2) _ _ hu
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨v.2,hv,by rw [A.down_up]⟩
  rintro x ⟨l,hx,hl⟩ y ⟨k,hy,hk⟩ a b ha hb he
  refine ⟨a*l+b*k,convex_convexHull ℝ _ hx hy ha hb he,?_⟩
  simp only [down,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hl hk ⊢
  linarith only [A.jensen x.1 y.1 ha hb he,mul_le_mul_of_nonneg_left hl ha,
    mul_le_mul_of_nonneg_left hk hb]

lemma located {v : E} (hu : u ∈ A.extend S) (ht : Touch (A.extend S) u v) :
    A.down u ∈ A.core S := by
  obtain ⟨d,hd,he⟩ := A.project hu
  have hh := touch_iff.mp ht _ (subset_convexHull ℝ _ (mem_image_of_mem A.up hd))
  simp only [up,sub_self,inner_zero_right] at hh
  have e : d=(A.down u).2 := le_antisymm he (by simp only [down];linarith only [hh])
  rw [e] at hd
  exact hd

lemma pull {v : E} (hu : u ∈ A.extend S) (ht : Touch (A.extend S) u v) :
    Touch (A.core S) (A.down u) (v-A.grad u.1) := by
  rw [touch_iff]
  intro w hw
  let x := u.1
  let z := w.1-u.1
  have hl : 0 ≤ w.2-(A.down u).2-⟪v-A.grad x,z⟫ := by
    apply along_line (C:=‖z‖^2/(2*ε))
    intro t ht0 ht1
    let j := (1-t) • A.down u+t • w
    have hj : j ∈ A.core S := convex_convexHull ℝ _ (A.located hu ht) hw
      (sub_nonneg.mpr ht1) ht0.le (by linarith)
    have h1 := touch_iff.mp ht _ (subset_convexHull ℝ _ (mem_image_of_mem A.up hj))
    have e1 : j.1-u.1=t • z := by
      simp only [j,down,Prod.fst_add,Prod.smul_fst,z]
      module
    have e2 : j.2=(1-t)*(u.2-A.φ x)+t*w.2 := rfl
    change u.2+⟪v,j.1-u.1⟫ ≤ j.2+A.φ j.1 at h1
    rw [e1,e2,real_inner_smul_right] at h1
    have h2 := A.rem_le u.1 j.1
    rw [rem,e1,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht0,
      mul_pow,mul_div_assoc] at h2
    rw [inner_sub_left]
    change _ * (w.2-(u.2-A.φ x)-_) + _ ≥ 0
    change A.φ j.1-A.φ x-t*⟪A.grad x,z⟫ ≤ _ at h2
    linarith only [h1,h2]
  change (A.down u).2+⟪v-A.grad x,z⟫ ≤ w.2
  linarith only [hl]

lemma strong {v : E} (hu : u ∈ A.extend S) (ht : Touch (A.extend S) u v) {w : E × ℝ}
    (hw : w ∈ S) :
    u.2+⟪v,w.1-u.1⟫+A.rem u.1 w.1 ≤ w.2 := by
  have h := touch_iff.mp (A.pull hu ht) (A.down w)
    (subset_convexHull ℝ _ (mem_image_of_mem _ hw))
  simp only [down,inner_sub_left] at h
  unfold rem
  linarith only [h]

lemma nonneg (x : E) : 0 ≤ A.φ x := by
  have h := A.rem_nn 0 x
  rw [rem,A.zero (inner_zero_right _),A.zero_grad (inner_zero_right _),inner_zero_left] at h
  simpa using h

lemma push {v : E} (h : ∀ w ∈ S, u.2+⟪v,w.1-u.1⟫+A.φ w.1 ≤ w.2) :
    Touch (A.extend S) u v := by
  have hv : Touch (A.core S) u v := by
    intro w hw
    apply hull_ind (P:=fun t => price v u ≤ price v t) _ _ hw
    · rintro _ ⟨z,hz,rfl⟩
      have h1 := h z hz
      rw [inner_sub_right] at h1
      simp only [price,down]
      linarith only [h1]
    intro x hx y hy a b ha hb he
    rw [price_mix]
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun t => t*price v u) he]
  intro w hw
  apply hull_ind (P:=fun t => price v u ≤ price v t) _ _ hw
  · rintro _ ⟨z,hz,rfl⟩
    have h1 := hv z hz
    simp only [price,up] at h1 ⊢
    linarith only [h1,A.nonneg z.1]
  intro x hx y hy a b ha hb he
  rw [price_mix]
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
    congrArg (fun t => t*price v u) he]
