import Family.OSegment
/-! Every extended set has the global support bound except at its new tip. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

variable {ε s t T : ℝ} {x y Y : E} {S : Set (E × ℝ)} {Z : ℝ → E}
omit [CompleteSpace E]

variable {A : Axis E ε} {u : E × ℝ} {v : E}

lemma old_support (hor : ∀ w ∈ S, ⟪A.e,w.1⟫=0) (hu : u ∈ S)
    (h : Touch (A.core (S ∪ graphArc ε s T Z)) (A.down u) (v-A.grad x)) :
    Touch S u v := by
  intro w hw
  have hh := h (A.down w) (subset_convexHull ℝ _ (mem_image_of_mem _ (Or.inl hw)))
  simpa only [price,Axis.down,A.zero (hor u hu),A.zero (hor w hw),inner_sub_left,
    Axis.grad,real_inner_smul_left,hor u hu,hor w hw,mul_zero,sub_zero] using hh

namespace Segment
variable (P : Segment ε s T Z) (B : Bundle ε T (Z T) S)

include P B in
lemma classify {w : E × ℝ} (hw : w ∈ S ∪ graphArc ε s T Z)
    (h : Touch (A.core (S ∪ graphArc ε s T Z)) (A.down w) v) :
    (w ∈ S ∧ w.1 ≠ Z T) ∨ w ∈ graphArc ε s T Z := by
  rcases hw with ho|hn
  · by_cases he : w.1 = Z T
    · have hh := A.restore h _ (Or.inl B.tip)
      simp only [price,he] at hh
      have hh' : w.2 = ht ε T := le_antisymm (by linarith only [hh]) (B.low ho)
      rw [show w=(Z T,ht ε T) by exact Prod.ext he hh']
      exact Or.inr P.start
    exact Or.inl ⟨ho,he⟩
  exact Or.inr hn

include P B in
lemma pl (A : Axis E ε) (hor : ∀ w ∈ S, ⟪A.e,w.1⟫=0)
    (hu : u ∈ A.extend (S ∪ graphArc ε s T Z))
    (h : Touch (A.extend (S ∪ graphArc ε s T Z)) u v) (hn : u.1 ≠ Z s) :
    2*u.2 ≤ ε*‖v‖^2 := by
  obtain ⟨F,hf,hmem,z,hz,hfz,huz,hmax⟩ := A.peak (B.compact.union P.compact) hu h
  have hzz := (hmem _ hfz).2
  rcases P.classify B hz hzz with ⟨ho,hne⟩|⟨t,ht',rfl⟩
  · exact (mul_le_mul_of_nonneg_left huz (by norm_num : (0:ℝ) ≤ 2)).trans
      (B.pl _ ho _ (old_support hor ho hzz) hne)
  change u.2 ≤ ht ε t at huz
  have hts : s < t := by
    refine ht'.1.lt_of_ne ?_
    intro he
    rw [←he] at huz
    exact (wall_lt P.pos P.nn hn).not_ge ((A.preserve P.nn (P.growth B) _ hu).trans huz)
  have hzv := A.restore hzz
  have hl := P.velocity ht' hts (v:=v-A.grad u.1+A.grad (Z t)) (fun w hw => hzv w (Or.inr hw))
  apply A.carry (P.nn.trans ht'.1) _ hl
  refine A.radial (P.nn.trans ht'.1) ?_ hf
  intro w hw
  obtain ⟨hw',hh⟩ := hmem w hw
  rw [←A.down_up w] at hh
  have htop := hmax w hw
  change (A.up w).2 ≤ ht ε t at htop
  rcases P.classify B hw' hh with ⟨ho,hne⟩|⟨l,hl',he⟩
  · have hi := (wall_lt P.pos B.hT hne).trans_le (B.growth _ ho)
    have he := (ht_mono P.pos (P.nn.trans ht'.1)).mpr (ht'.2.trans (le_abs_self T))
    exact (hi.not_ge (htop.trans he)).elim
  change (Z l,ht ε l)=A.up w at he
  change t*‖Z t-(A.up w).1‖ ≤ 2*(ht ε t-(A.up w).2)
  rw [←he] at htop ⊢
  exact P.chord ht' hl' htop

include P B in
theorem extend [FiniteDimensional ℝ E] (A : Axis E ε) (hor : ∀ w ∈ S, ⟪A.e,w.1⟫=0) :
    Bundle ε s (Z s) (A.extend (S ∪ graphArc ε s T Z)) :=
  ⟨P.pos,P.nn,A.compact (B.compact.union P.compact),convex_convexHull ℝ _,
    A.includes (Or.inr P.stop),A.preserve P.nn (P.growth B),
    fun _ hu _ h hn => P.pl B A hor hu h hn⟩

include P B in
theorem ready [FiniteDimensional ℝ E] (A : Axis E ε) (hor : ∀ w ∈ S, ⟪A.e,w.1⟫=0)
    (hs : ⟪A.e,Z s⟫=A.G) (hb : ∀ t ∈ Icc s T, ⟪A.e,Z t⟫ ≤ A.G) :
    Ready A s (Z s) (A.extend (S ∪ graphArc ε s T Z)) := by
  refine ⟨P.extend B A hor,hs,?_,fun _ hu _ h => A.strong hu h (Or.inr P.stop)⟩
  intro w hw
  refine A.shadow (K:={x | ⟪A.e,x⟫ ≤ A.G}) ?_ ?_ hw
  · intro x hx y hy a b ha hb he
    simp only [mem_ofPred_eq,inner_add_right,real_inner_smul_right] at hx hy ⊢
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun t => t*A.G) he]
  rintro u (hu|⟨t,h,rfl⟩)
  · change ⟪A.e,u.1⟫ ≤ A.G
    rw [hor u hu,←hor _ B.tip]
    exact (show ⟪A.e,Z T⟫ ≤ A.G from hb T (right_mem_Icc.mpr P.len.le))
  exact hb _ h
