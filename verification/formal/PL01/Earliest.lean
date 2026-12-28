import PL01.Hull
/-! PL for the Moreau envelope of a lifted curve. The order is by decreasing
remaining tangential magnitude w = a(s₀-t), so first contact maximizes w. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def height (a : ℝ) (y : E) (w : ℝ) := w^2/(2*a)+1/4*‖y‖^2
def tag (a : ℝ) (k : E × ℝ) := (k.1,height a k.1 k.2)
def score (a : ℝ) (q : E) (k : E × ℝ) := height a k.1 k.2-⟪q,k.1⟫
def cone (a : ℝ) := (1-2*a)/4

def Chord (a : ℝ) (T : E) (u v : E × ℝ) : Prop :=
  a*‖v.1-u.1‖ ≤ u.2-v.2 ∧ cone a*(u.2-v.2) ≤ a*⟪T,v.1-u.1⟫

lemma chord_refl (a : ℝ) (T : E) (k : E × ℝ) : Chord a T k k := by simp [Chord]

lemma Chord.trans {a : ℝ} {T : E} {x y z : E × ℝ} (ha : 0 < a)
    (h : Chord a T x y) (h' : Chord a T y z) : Chord a T x z := by
  constructor
  · have hh := dist_triangle z.1 y.1 x.1
    simp only [dist_eq_norm] at hh
    linarith only [h.1,h'.1,mul_le_mul_of_nonneg_left hh ha.le]
  · have h1 := h.2
    have h2 := h'.2
    rw [inner_sub_right] at h1 h2 ⊢
    linarith only [h1,h2]

omit [InnerProductSpace ℝ E] in
lemma tag_cont (a : ℝ) : Continuous (tag (E:=E) a) := by unfold tag height;fun_prop
lemma score_cont (a : ℝ) (q : E) : Continuous (score a q) := by unfold score height;fun_prop

structure Trace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : ℝ) where
  K : Set (E × ℝ)
  pos : 0 < a
  compact : IsCompact K
  nonempty : K.Nonempty
  nonneg : ∀ u ∈ K, 0 ≤ u.2
  tangent : ∀ u ∈ K, ∀ q : E, IsMinOn (score a q) K u →
    ∃ T : E, ‖T‖ = 1 ∧ u.2*⟪q-(1/2:ℝ) • u.1,T⟫ ≤ -(u.2^2) ∧
      ∀ v ∈ K, v.2 ≤ u.2 → Chord a T u v

lemma chord_face {a : ℝ} {T : E} {u v : E × ℝ} (ha : 0 < a)
    (hw : 0 ≤ v.2) (hv : v.2 ≤ u.2) (hc : Chord a T u v) :
    0 ≤ (Form.faceBound (tag a u) T u.2 a).f (tag a v) := by
  have hk := mul_le_mul_of_nonneg_left hc.2 (hw.trans hv)
  have hl := pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg _)) hc.1 2
  rw [mul_pow,norm_sub_sq_real,real_inner_comm u.1 v.1] at hl
  unfold cone at hk
  simp only [Form.faceBound,tag,height,inner_sub_right (𝕜:=ℝ) u.1,real_inner_self_eq_norm_sq]
  field_simp
  apply le_of_mul_le_mul_left _ ha
  have h1 := mul_nonneg (mul_nonneg (apos ha).le hw) (sub_nonneg.mpr hv)
  unfold A at h1
  linarith only [hk,hl,h1]

lemma residual {a w : ℝ} {T p D : E}
    (ha : 0 < a) (ht : ‖T‖ = 1) (htp : w*⟪p,T⟫ ≤ -(w^2))
    (hd : a*⟪p,D⟫ ≤ w*⟪T,D⟫) :
    w^2+2*a*⟪p,D⟫-a/2*‖D‖^2 ≤ ‖p-(1/2:ℝ) • D‖^2 := by
  let c := p+w • T
  have hc : ‖c‖^2 ≤ ‖p‖^2-w^2 := by
    unfold c
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ht]
    linarith only [htp]
  have he : (1+a)*⟪p,D⟫ ≤ ⟪c,D⟫ := by
    rw [show c=p+w • T from rfl,inner_add_left,real_inner_smul_left]
    linarith only [hd]
  have hA := apos ha
  have hq := sq_nonneg ‖(1+a) • c - A a • D‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hA,abs_of_pos (by positivity : 0 < 1+a)] at hq
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  apply le_of_mul_le_mul_left _ (show 0 < (1+a)^2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(1+a)*A a by positivity)
  have h2 := mul_nonneg (show 0 ≤ A a*a^2 by positivity) (sq_nonneg ‖D‖)
  unfold A at hq h1 h2
  linarith only [hq,h1,h2,mul_le_mul_of_nonneg_left hc (sq_nonneg (1+a))]

lemma of_contact {a : ℝ} {T g : E} {u k : E × ℝ} (ha : 0 < a)
    (ht : ‖T‖ = 1)
    (he : (Form.slack u (g+(1/2:ℝ) • u.1)).f (tag a k) = 0)
    (hn : k.2*⟪g+(1/2:ℝ) • u.1-(1/2:ℝ) • k.1,T⟫ ≤ -(k.2^2))
    (hf : 0 ≤ (Form.faceBound (tag a k) T k.2 a).f u) :
    2*a*energy (1/2) u ≤ ‖g‖^2 := by
  let D := u.1-k.1
  let p := g+(1/2:ℝ) • u.1-(1/2:ℝ) • k.1
  have h : ⟪p,D⟫ = u.2-height a k.1 k.2 - 1/2*⟪k.1,D⟫ := by
    simp only [Form.slack,tag,show k.1-u.1 = -D by unfold D;abel,inner_neg_right] at he
    rw [show p = g+(1/2:ℝ) • u.1-(1/2:ℝ) • k.1 from rfl,
      inner_sub_left,real_inner_smul_left]
    linarith only [he]
  have hd : a*⟪p,D⟫ ≤ k.2*⟪T,D⟫ := by
    rw [h]
    change 0 ≤ 2*k.2*⟪T,D⟫ - 2*a*(u.2-height a k.1 k.2-(1/2)*⟪k.1,D⟫) at hf
    linarith only [hf]
  have hr := residual ha ht hn hd
  rw [show p-(1/2:ℝ) • D = g by unfold p D;module] at hr
  refine le_trans (le_of_eq ?_) hr
  rw [h]
  unfold D height energy
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm u.1 k.1]
  field_simp
  ring

namespace Trace
variable {a : ℝ} (C : Trace E a)
def S := tag a '' C.K
lemma Kcompact : IsCompact C.S := C.compact.image (tag_cont _)
lemma Sne : C.S.Nonempty := C.nonempty.image (tag _)
omit [InnerProductSpace ℝ E] in
lemma energy_tag (k : E × ℝ) : energy (1/2) (tag a k) = k.2^2/(2*a) := by
  simp only [energy,tag,height]
  ring

theorem support_pl {u : E × ℝ} {g : E} (hu : u ∈ hull C.S)
    (hs : Support (hull C.S) (1/2) u g) : 2*a*energy (1/2) u ≤ ‖g‖^2 := by
  let q := g+(1/2:ℝ) • u.1
  let L := Form.slack u q
  have h0 : L.f u = 0 := by simp [L,Form.slack]
  have h1 : ∀ v ∈ C.S, 0 ≤ L.f v := by
    intro v hv
    change 0 ≤ v.2-u.2-⟪q,v.1-u.1⟫
    have hh : u.2+⟪q,v.1-u.1⟫ ≤ v.2 := hs v (in_hull hv)
    linarith only [hh]
  obtain ⟨_,⟨k,hk,rfl⟩,he⟩ := L.exists_contact C.Kcompact C.Sne h1 hu h0
  let J := C.K ∩ {k | L.f (tag a k) = 0}
  have hJ : IsCompact J := C.compact.inter_right
    (isClosed_eq (L.cont.comp (tag_cont _)) continuous_const)
  obtain ⟨k₀,hm₀,hmax⟩ := hJ.exists_isMaxOn (f:=Prod.snd) ⟨k,hk,he⟩ continuous_snd.continuousOn
  have heq : L.f (tag a k₀) = 0 := hm₀.2
  have hmin : IsMinOn (score a q) C.K k₀ := by
    apply isMinOn_iff.mpr
    intro x hx
    have h := h1 (tag a x) (mem_image_of_mem _ hx)
    have h' := heq
    simp only [L,Form.slack,tag,inner_sub_right] at h h'
    unfold score
    linarith only [h,h']
  obtain ⟨T,hT,hp,hv⟩ := C.tangent k₀ hm₀.1 q hmin
  apply of_contact C.pos hT heq hp
  apply L.face _ C.Kcompact h1 hu h0
  rintro _ ⟨v,hv',rfl⟩ he'
  have hy : v.2 ≤ k₀.2 := isMaxOn_iff.mp hmax v ⟨hv',he'⟩
  exact chord_face C.pos (C.nonneg v hv') hy (hv _ hv' hy)

variable [CompleteSpace E]
def lift : Lift E where
  S := hull C.S
  m := 1/2
  cap := le_rfl
  cvx := (convex_convexHull ℝ C.S).closure
  att x := by
    obtain ⟨u,hu⟩ := C.Sne
    apply (compact_hull C.Kcompact).exists_isMinOn ⟨u,in_hull hu⟩
    apply Continuous.continuousOn
    unfold cost energy
    fun_prop

def objective : Smooth E where
  f := C.lift.value
  g := C.lift.grad
  lip := C.lift.lip
  grad := C.lift.gradient

theorem objective_pl : PL C.objective (a/(1+a)) :=
  C.lift.pl C.pos (fun _ hu _ hs => C.support_pl hu hs)

theorem objective_nn (x : E) : 0 ≤ C.objective.f x := by
  apply C.lift.nonneg _ x
  refine hull_nonneg ?_
  rintro _ ⟨k,hk,rfl⟩
  rw [energy_tag]
  exact div_nonneg (sq_nonneg _) (mul_pos (by norm_num) C.pos).le

theorem at_score_min {k : E × ℝ} (hk : k ∈ C.K) {g : E}
    (hm : IsMinOn (score a (g+(1/2:ℝ) • k.1)) C.K k) :
    C.objective.g (k.1+g) = g ∧
      C.objective.f (k.1+g) = k.2^2/(2*a)+‖g‖^2/2 := by
  have hs : Support C.S (1/2) (tag a k) g := by
    rintro _ ⟨v,hv,rfl⟩
    have h := isMinOn_iff.mp hm v hv
    simp only [tag,inner_sub_right,score] at h ⊢
    linarith only [h]
  have htag : tag a k ∈ C.lift.S := in_hull (mem_image_of_mem _ hk)
  have hg : k.1+g-(tag a k).1 = g := add_sub_cancel_left _ _
  have hj := C.lift.hit (k.1+g) htag (by rw [hg];exact hull_support hs)
  rw [cost,hg,show C.lift.m = 1/2 by rfl,energy_tag] at hj
  exact hj

theorem zero_at_end {k : E × ℝ} (hk : k ∈ C.K) (he : k.2 = 0) :
    C.objective.f k.1 = 0 := by
  have hv := isMinOn_iff.mp (C.lift.minimal k.1) (tag a k) (in_hull (mem_image_of_mem _ hk))
  apply le_antisymm _ (C.objective_nn _)
  refine hv.trans ?_
  change cost (1/2) k.1 (tag a k) ≤ 0
  rw [cost,energy_tag,he]
  simp [tag]

#print axioms objective_pl
end Trace
end PL01
