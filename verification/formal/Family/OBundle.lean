import Family.OWall
/-! A lower support invariant at every point except the current end. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

variable {ε s t T : ℝ} {x y Y : E} {S : Set (E × ℝ)}

structure Bundle (ε T : ℝ) (Y : E) (S : Set (E × ℝ)) : Prop where
  hε : 0 < ε
  hT : 0 ≤ T
  compact : IsCompact S
  cvx : Convex ℝ S
  tip : (Y,ht ε T) ∈ S
  growth : ∀ u ∈ S, wall ε T Y u.1 ≤ u.2
  pl : ∀ u ∈ S, ∀ v, Touch S u v → u.1 ≠ Y → 2*u.2 ≤ ε*‖v‖^2

omit [CompleteSpace E] in
lemma singleton (he : 0 < ε) (hT : 0 ≤ T) (Y : E) : Bundle ε T Y {(Y,ht ε T)} := by
  refine ⟨he,hT,isCompact_singleton,convex_singleton _,rfl,?_,?_⟩
  · rintro _ rfl
    exact (wall_at _ _ _).le
  · rintro _ rfl _ _ hn
    exact (hn rfl).elim

omit [CompleteSpace E] in
lemma touch_support {u : E × ℝ} {v : E} : Touch S u v ↔ Support S 0 u v := by
  simp only [touch_iff,Support,zero_smul,add_zero]

namespace Bundle
variable (B : Bundle ε T Y S)
include B

omit [CompleteSpace E] in
lemma low {u : E × ℝ} (hu : u ∈ S) : ht ε T ≤ u.2 :=
  (wall_min B.hε B.hT Y u.1).trans (B.growth u hu)

omit [CompleteSpace E] in
lemma nn {u : E × ℝ} (hu : u ∈ S) : 0 ≤ u.2 :=
  (show 0 ≤ ht ε T by have := B.hε;unfold ht;positivity).trans (B.low hu)

omit [CompleteSpace E] in
def model : Lift E where
  S := S
  m := 0
  cap := by norm_num
  cvx := B.cvx
  att x := B.compact.exists_isMinOn ⟨_,B.tip⟩
    (show Continuous (cost 0 x) by unfold cost energy;fun_prop).continuousOn

def fn := Interp.smooth B.model

lemma support (x : E) : Touch S (B.model.pt x) (B.fn.g x) :=
  touch_support.mpr (B.model.support x)

lemma val (x : E) :
    B.fn.f x=(B.model.pt x).2+‖x-(B.model.pt x).1‖^2/2 := by
  change cost 0 x _=_
  simp [cost,energy]

lemma strong : Strong B.fn 0 := by
  have h := Interp.lower B.model
  change Strong B.fn (-(0:ℝ)/(1-0)) at h
  simpa using h

lemma zero_at (hz : T=0) : B.fn.f Y=0 := by
  have h1 : cost 0 Y (B.model.pt Y) ≤ cost 0 Y (Y,ht ε T) :=
    isMinOn_iff.mp (B.model.minimal Y) _ B.tip
  have h2 := B.nn (B.model.mem Y)
  rw [show cost 0 Y (Y,ht ε T)=0 by simp [cost,energy,hz,ht]] at h1
  simp [cost,energy] at h1
  rw [B.val]
  linarith only [h1,h2,sq_nonneg ‖Y-(B.model.pt Y).1‖]

theorem global_pl (hz : T=0) : PL B.fn (1/(1+ε)) := by
  have he := B.hε
  intro x
  let u := B.model.pt x
  have hu : u ∈ S := B.model.mem x
  have hh : 2*u.2 ≤ ε*‖B.fn.g x‖^2 := by
    by_cases h : u.1=Y
    · have hi := (B.support x) _ B.tip
      change price (B.fn.g x) u ≤ price (B.fn.g x) (Y,ht ε T) at hi
      simp only [price,h,hz,ht] at hi
      linarith only [hi,mul_nonneg he.le (sq_nonneg ‖B.fn.g x‖)]
    exact B.pl u hu _ (B.support x) h
  rw [B.val]
  change 2*(1/(1+ε))*(u.2+‖B.fn.g x‖^2/2) ≤ _
  field_simp
  linarith only [hh]

lemma min_is (x : E) : 0 ≤ B.fn.f x ∧ (B.fn.f x=0 → x=Y) := by
  let u := B.model.pt x
  have hu : u ∈ S := B.model.mem x
  have h0 : 0 ≤ ht ε T := by have := B.hε;unfold ht;positivity
  have hh := B.nn hu
  rw [B.val]
  change 0 ≤ u.2+‖x-u.1‖^2/2 ∧ (_ → _)
  refine ⟨by positivity,?_⟩
  intro h
  change u.2+‖x-u.1‖^2/2=0 at h
  have e : x=u.1 := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [h,hh]))
  rw [e]
  by_contra! hn
  linarith only [h,h0,sq_nonneg ‖x-u.1‖,wall_lt B.hε B.hT hn,B.growth _ hu]

lemma last (e : E) (hn : ‖e‖ ≤ 1) (h : ⟪e,Y⟫=s) (hx : ⟪e,x⟫=0) :
    2*B.fn.f x ≥ ε*T^2+2*T*s-T^2 := by
  let u := B.model.pt x
  have hu : u ∈ S := B.model.mem x
  have hs (z : E) : ⟪e,z⟫ ≤ ‖z‖ :=
    (real_inner_le_norm e z).trans (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg z))
  have h1 := hs (u.1-x)
  have h2 := hs (Y-u.1)
  rw [inner_sub_right,hx] at h1
  rw [inner_sub_right,h] at h2
  have h3 := B.growth u hu
  unfold wall ht at h3
  have he := B.hε
  rw [norm_sub_rev] at h1 h2
  rw [B.val]
  change 2*(u.2+‖x-u.1‖^2/2) ≥ _
  linarith only [h3,sq_nonneg (‖x-u.1‖-T),mul_le_mul_of_nonneg_left h1 B.hT,
    mul_le_mul_of_nonneg_left h2 B.hT,show 0≤‖u.1-Y‖^2/(2*ε) by positivity]

end Bundle

/-- Current positive axis, including the extra gap to its tip. -/
structure Ready (A : Axis E ε) (T : ℝ) (Y : E) (S : Set (E × ℝ)) : Prop
    extends Bundle ε T Y S where
  end_pt : ⟪A.e,Y⟫=A.G
  last_le : ∀ u ∈ S, ⟪A.e,u.1⟫ ≤ A.G
  slack : ∀ u ∈ S, ∀ v, Touch S u v →
      u.2+⟪v,Y-u.1⟫+A.rem u.1 Y ≤ ht ε T

omit [CompleteSpace E] in
lemma seed {A : Axis E ε} (h : ⟪A.e,Y⟫=A.G) (hT : 0 ≤ T) :
    Ready A T Y {(Y,ht ε T)} := by
  refine ⟨singleton A.level.pos hT _,h,?_,?_⟩
  · rintro _ rfl
    exact h.le
  rintro _ rfl v _
  simp [Axis.rem]
