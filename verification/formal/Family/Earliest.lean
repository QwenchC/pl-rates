import Family.Upper
/-! PL for the Moreau envelope of a lifted curve. The order is by decreasing
remaining tangential magnitude w = κ.a(s₀-t), so first contact maximizes w. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def height (κ : Param) (y : E) (w : ℝ) := w^2/(2*κ.a)+κ.m/2*‖y‖^2
def tag (κ : Param) (k : E × ℝ) := (k.1,height κ k.1 k.2)
def score (κ : Param) (q : E) (k : E × ℝ) := height κ k.1 k.2-⟪q,k.1⟫
def cone (κ : Param) := if 0 < κ.m then (κ.m-κ.a)/(4*κ.m) else 0

def Chord (κ : Param) (T : E) (u v : E × ℝ) : Prop :=
  κ.a*‖v.1-u.1‖ ≤ u.2-v.2 ∧ cone κ*(u.2-v.2) ≤ κ.a*⟪T,v.1-u.1⟫

lemma chord_refl (κ : Param) (T : E) (k : E × ℝ) : Chord κ T k k := by simp [Chord]

lemma Chord.trans {κ : Param} {T : E} {x y z : E × ℝ} (ha : 0 < κ.a)
    (h : Chord κ T x y) (h' : Chord κ T y z) : Chord κ T x z := by
  constructor
  · have hh := dist_triangle z.1 y.1 x.1
    simp only [dist_eq_norm] at hh
    linarith only [h.1,h'.1,mul_le_mul_of_nonneg_left hh ha.le]
  · have h1 := h.2
    have h2 := h'.2
    rw [inner_sub_right] at h1 h2 ⊢
    linarith only [h1,h2]

omit [InnerProductSpace ℝ E] in
lemma tag_cont (κ : Param) : Continuous (tag (E:=E) κ) := by unfold tag height;fun_prop
lemma score_cont (κ : Param) (q : E) : Continuous (score κ q) := by unfold score height;fun_prop

structure Trace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (κ : Param) where
  K : Set (E × ℝ)
  pos : 0 < κ.a
  compact : IsCompact K
  nonempty : K.Nonempty
  nonneg : ∀ u ∈ K, 0 ≤ u.2
  base : ∃ o : E, ∀ u ∈ K, κ.a*‖u.1-o‖ ≤ u.2
  tangent : ∀ u ∈ K, ∀ q : E, IsMinOn (score κ q) K u →
    ∃ T : E, ‖T‖ = 1 ∧ u.2*⟪q-κ.m • u.1,T⟫ ≤ -(u.2^2) ∧
      ∀ v ∈ K, v.2 ≤ u.2 → Chord κ T u v
variable {κ : Param}

def testForm (T u : E) (w : ℝ) : Form E where
  f v := ⟪T,v.1-u⟫-w
  cont := by fun_prop
  aff x y α β he := by
    simp only [Prod.fst_add,Prod.smul_fst,inner_sub_right,inner_add_right,real_inner_smul_right]
    linear_combination (⟪T,u⟫+w)*he

lemma face_pair {q : E} {u v : E × ℝ}
    (h : score κ q u = score κ q v) :
    2*κ.a*⟪q-κ.m • u.1,v.1-u.1⟫ = v.2^2-u.2^2+κ.a*κ.m*‖v.1-u.1‖^2 := by
  have ha := κ.ha
  simp only [score,height] at h
  rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm u.1 v.1]
  field_simp at h
  linarith only [h]

lemma face_pos {T q : E} {u v : E × ℝ} (hm : 0 < κ.m)
    (hw : 0 ≤ v.2) (hv : v.2 ≤ u.2) (hc : Chord κ T u v)
    (hs : score κ q u = score κ q v) :
    0 ≤ (testForm ((2*κ.m*u.2) • T-κ.a • (q-κ.m • u.1)) u.1 0).f (tag κ v) := by
  have ha := κ.ha
  have hk := hc.2
  rw [cone,ite_eq_left hm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hk
  have h' := mul_le_mul_of_nonneg_right hk (hw.trans hv)
  have hl := pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg _)) hc.1 2
  have h1 := mul_nonneg (mul_nonneg κ.hA.le hw) (sub_nonneg.mpr hv)
  simp only [testForm,tag,inner_sub_left,real_inner_smul_left,sub_zero]
  have ep := face_pair hs
  rw [inner_sub_left,real_inner_smul_left] at ep
  apply le_of_mul_le_mul_left _ ha
  linarith only [h',h1,mul_le_mul_of_nonneg_left hl hm.le,
    congrArg (fun x => κ.a*x) ep]

lemma face_nonpos {q : E} {u v : E × ℝ} (hm : κ.m ≤ 0)
    (hw : 0 ≤ v.2) (hv : v.2 ≤ u.2) (hs : score κ q u = score κ q v) (D : E) :
    0 ≤ (testForm ((-2:ℝ) • (q-κ.m • u.1-κ.m • D)) u.1 (κ.m*‖D‖^2)).f (tag κ v) := by
  have ha := κ.ha
  have h1 := pow_le_pow_left₀ hw hv 2
  have h2 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha.le hm)
    (sq_nonneg ‖D-(v.1-u.1)‖)
  rw [norm_sub_sq_real] at h2
  simp only [testForm,tag,real_inner_smul_left,inner_sub_left]
  have ep := face_pair hs
  rw [inner_sub_left,real_inner_smul_left] at ep
  apply le_of_mul_le_mul_left _ ha
  linarith only [h1,h2,ep]
lemma residual {w : ℝ} {T p D : E}
    (ht : ‖T‖ = 1) (htp : w*⟪p,T⟫ ≤ -(w^2))
    (hd : 0 < κ.m → κ.a*⟪p,D⟫ ≤ 2*κ.m*w*⟪T,D⟫)
    (hn : κ.m ≤ 0 → 2*⟪p,D⟫ ≤ κ.m*‖D‖^2) :
    w^2+2*κ.a*⟪p,D⟫-κ.a*κ.m*‖D‖^2 ≤ ‖p-κ.m • D‖^2 := by
  let c := p+w • T
  have hc : ‖c‖^2 ≤ ‖p‖^2-w^2 := by
    unfold c
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,ht]
    linarith only [htp]
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rcases le_or_gt κ.m 0 with hm|hm
  · linarith only [hc,sq_nonneg ‖c‖,mul_le_mul_of_nonneg_left (hn hm) κ.hA.le]
  have ha := κ.ha
  have hA := κ.hA
  have he : (2*κ.m+κ.a)*⟪p,D⟫ ≤ 2*κ.m*⟪c,D⟫ := by
    rw [show c=p+w • T from rfl,inner_add_left,real_inner_smul_left]
    linarith only [hd hm]
  have hq := sq_nonneg ‖(2*κ.m+κ.a) • c - (2*κ.m*(κ.a+κ.m)) • D‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*κ.m+κ.a),
    abs_of_pos (by positivity : 0 < 2*κ.m*(κ.a+κ.m))] at hq
  apply le_of_mul_le_mul_left _ (show 0 < (2*κ.m+κ.a)^2 by positivity)
  have h1 := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(2*κ.m+κ.a)*(κ.a+κ.m) by positivity)
  have h2 := mul_nonneg (show 0 ≤ κ.m*(κ.a+κ.m)*κ.a^2 by positivity) (sq_nonneg ‖D‖)
  linarith only [hq,h1,h2,mul_le_mul_of_nonneg_left hc (sq_nonneg (2*κ.m+κ.a))]
namespace Trace
variable {κ : Param} (C : Trace E κ)
def S := tag κ '' C.K
lemma Kcompact : IsCompact C.S := C.compact.image (tag_cont _)
lemma Sne : C.S.Nonempty := C.nonempty.image (tag _)
omit [InnerProductSpace ℝ E] in
lemma energy_tag (k : E × ℝ) : energy κ.m (tag κ k) = k.2^2/(2*κ.a) := by
  simp only [energy,tag,height]
  ring

theorem support_pl {u : E × ℝ} {g : E} (hu : u ∈ hull C.S)
    (hs : Support (hull C.S) κ.m u g) : 2*κ.a*energy κ.m u ≤ ‖g‖^2 := by
  let q := g+κ.m • u.1
  let L := Form.slack u q
  have h0 : L.f u = 0 := by simp [L,Form.slack]
  have h1 : ∀ v ∈ C.S, 0 ≤ L.f v := by
    intro v hv
    change 0 ≤ v.2-u.2-⟪q,v.1-u.1⟫
    have hh : u.2+⟪q,v.1-u.1⟫ ≤ v.2 := hs v (in_hull hv)
    linarith only [hh]
  obtain ⟨_,⟨k,hk,rfl⟩,he⟩ := L.exists_contact C.Kcompact C.Sne h1 hu h0
  let J := C.K ∩ {k | L.f (tag κ k) = 0}
  have hJ : IsCompact J := C.compact.inter_right
    (isClosed_eq (L.cont.comp (tag_cont _)) continuous_const)
  obtain ⟨k₀,hm₀,hmax⟩ := hJ.exists_isMaxOn (f:=Prod.snd) ⟨k,hk,he⟩ continuous_snd.continuousOn
  have heq : L.f (tag κ k₀) = 0 := hm₀.2
  have hmin : IsMinOn (score κ q) C.K k₀ := by
    apply isMinOn_iff.mpr
    intro x hx
    have h := h1 (tag κ x) (mem_image_of_mem _ hx)
    have h' := heq
    simp only [L,Form.slack,tag,inner_sub_right] at h h'
    unfold score
    linarith only [h,h']
  obtain ⟨T,hT,hp,hv⟩ := C.tangent k₀ hm₀.1 q hmin
  have scoreEq (v : E × ℝ) (he' : L.f (tag κ v) = 0) : score κ q k₀ = score κ q v := by
    have h' := heq
    simp only [L,Form.slack,tag,inner_sub_right] at he' h'
    unfold score
    linarith only [h',he']
  let D := u.1-k₀.1
  let p := q-κ.m • k₀.1
  have pos (hm : 0 < κ.m) : κ.a*⟪p,D⟫ ≤ 2*κ.m*k₀.2*⟪T,D⟫ := by
    have hh : 0 ≤ (testForm ((2*κ.m*k₀.2) • T-κ.a • p) k₀.1 0).f u := by
      apply L.face _ C.Kcompact h1 hu h0
      rintro _ ⟨v,hv',rfl⟩ he'
      have hy : v.2 ≤ k₀.2 := isMaxOn_iff.mp hmax v ⟨hv',he'⟩
      exact face_pos hm (C.nonneg v hv') hy (hv _ hv' hy) (scoreEq v he')
    simp only [testForm,inner_sub_left,real_inner_smul_left,sub_zero] at hh
    exact sub_nonneg.mp hh
  have neg (hm : κ.m ≤ 0) : 2*⟪p,D⟫ ≤ κ.m*‖D‖^2 := by
    have hh : 0 ≤ (testForm ((-2:ℝ) • (p-κ.m • D)) k₀.1 (κ.m*‖D‖^2)).f u := by
      apply L.face _ C.Kcompact h1 hu h0
      rintro _ ⟨v,hv',rfl⟩ he'
      have hy : v.2 ≤ k₀.2 := isMaxOn_iff.mp hmax v ⟨hv',he'⟩
      exact face_nonpos hm (C.nonneg v hv') hy (scoreEq v he') D
    change 0 ≤ ⟪(-2:ℝ) • (p-κ.m • D),D⟫-κ.m*‖D‖^2 at hh
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
    linarith only [hh]
  have hr := residual hT hp pos neg
  change _ ≤ ‖p-κ.m • D‖^2 at hr
  rw [show p-κ.m • D=g by unfold p q D;module] at hr
  refine le_trans (le_of_eq ?_) hr
  have h : ⟪p,D⟫ = u.2-height κ k₀.1 k₀.2-κ.m*⟪k₀.1,D⟫ := by
    simp only [L,Form.slack,tag,show k₀.1-u.1 = -D by unfold D;abel,inner_neg_right] at heq
    rw [show p = q-κ.m • k₀.1 from rfl,inner_sub_left,real_inner_smul_left]
    linarith only [heq]
  change _ = k₀.2^2+2*κ.a*⟪p,D⟫-κ.a*κ.m*‖D‖^2
  rw [h]
  unfold D height energy
  rw [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,real_inner_comm u.1 k₀.1]
  have := κ.ha
  field_simp
  ring

lemma hull_growth {S : Set (E × ℝ)} {o : E}
    (hs : ∀ v ∈ S, κ.a/2*‖v.1-o‖^2 ≤ energy κ.m v)
    (u : E × ℝ) (hu : u ∈ hull S) : κ.a/2*‖u.1-o‖^2 ≤ energy κ.m u := by
  let q := κ.m • u.1 + κ.a • (u.1-o)
  let B := κ.a/2*‖u.1-o‖^2 + κ.m/2*‖u.1‖^2
  have hh : ∀ v ∈ S, 0 ≤ (Form.slack (u.1,B) q).f v := by
    intro v hv
    have h := hs v hv
    unfold energy at h
    have h1 := mul_nonneg κ.hA.le (sq_nonneg ‖v.1-u.1‖)
    have h2 : ‖v.1-u.1‖^2 = ‖v.1-o-(u.1-o)‖^2 := by congr 2;abel
    rw [norm_sub_sq_real,real_inner_comm u.1 v.1] at h1
    rw [norm_sub_sq_real (v.1-o),real_inner_comm (u.1-o) (v.1-o)] at h2
    have h3 := congrArg (fun x => κ.a*x) h2
    rw [norm_sub_sq_real v.1 u.1,real_inner_comm u.1 v.1] at h3
    change 0 ≤ v.2-B-⟪q,v.1-u.1⟫
    unfold q B
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right (𝕜:=ℝ) u.1,
      real_inner_self_eq_norm_sq,show v.1-u.1=v.1-o-(u.1-o) by abel,inner_sub_right,
      real_inner_self_eq_norm_sq]
    linarith only [h,h1,h3]
  have he := Form.extend _ hh hu
  simp only [Form.slack,sub_self,inner_zero_right,sub_zero,B] at he
  unfold energy
  linarith only [he]

variable [CompleteSpace E]
def lift : Lift E where
  S := hull C.S
  m := κ.m
  cap := κ.hm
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

theorem objective_pl : PL C.objective (κ.a/(1+κ.a)) :=
  C.lift.pl C.pos (fun _ hu _ hs => C.support_pl hu hs)
theorem objective_nn (x : E) : 0 ≤ C.objective.f x := by
  apply C.lift.nonneg _ x
  obtain ⟨o,h⟩ := C.base
  have ha := κ.ha
  have hb : ∀ v ∈ C.S, κ.a/2*‖v.1-o‖^2 ≤ energy κ.m v := by
    rintro _ ⟨k,hk,rfl⟩
    rw [energy_tag]
    change κ.a/2*‖k.1-o‖^2 ≤ k.2^2/(2*κ.a)
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [pow_le_pow_left₀ (by positivity) (h _ hk) 2]
  intro v hv
  exact (show 0 ≤ κ.a/2*‖v.1-o‖^2 by positivity).trans (hull_growth hb v hv)

omit [CompleteSpace E] in
lemma mix (κ : Param) (s t : E) :
    κ.lower/2*‖s‖^2 ≤ -κ.m/2*‖t‖^2+‖s-t‖^2/2 := by
  have hn := κ.hn
  have hh := sq_nonneg ‖s-(1-κ.m) • t‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hn] at hh
  rw [Param.lower,norm_sub_sq_real]
  field_simp
  linarith only [hh]

theorem objective_lower : Strong C.objective κ.lower := by
  intro x y
  let u := C.lift.pt x
  let v := C.lift.pt y
  have hh : energy κ.m u+⟪x-u.1,v.1-u.1⟫-κ.m/2*‖v.1-u.1‖^2 ≤ energy κ.m v :=
    (C.lift.support x).weak (C.lift.mem y)
  change energy κ.m u+‖x-u.1‖^2/2+⟪x-u.1,y-x⟫+κ.lower/2*‖y-x‖^2 ≤
    energy κ.m v+‖y-v.1‖^2/2
  rw [show y-v.1=x-u.1+((y-x)-(v.1-u.1)) by abel,norm_add_sq_real,
    inner_sub_right (𝕜:=ℝ) (x-u.1) (y-x)]
  linarith only [hh,mix κ (y-x) (v.1-u.1)]

theorem at_score_min {k : E × ℝ} (hk : k ∈ C.K) {g : E}
    (hm : IsMinOn (score κ (g+κ.m • k.1)) C.K k) :
    C.objective.g (k.1+g) = g ∧
      C.objective.f (k.1+g) = k.2^2/(2*κ.a)+‖g‖^2/2 := by
  have hs : Support C.S κ.m (tag κ k) g := by
    rintro _ ⟨v,hv,rfl⟩
    have h := isMinOn_iff.mp hm v hv
    simp only [tag,inner_sub_right,score] at h ⊢
    linarith only [h]
  have htag : tag κ k ∈ C.lift.S := in_hull (mem_image_of_mem _ hk)
  have hg : k.1+g-(tag κ k).1 = g := add_sub_cancel_left _ _
  have hj := C.lift.hit (k.1+g) htag (by rw [hg];exact hull_support hs)
  rw [cost,hg,show C.lift.m = κ.m by rfl,energy_tag] at hj
  exact hj

theorem zero_at_end {k : E × ℝ} (hk : k ∈ C.K) (he : k.2 = 0) :
    C.objective.f k.1 = 0 := by
  have hv := isMinOn_iff.mp (C.lift.minimal k.1) (tag κ k) (in_hull (mem_image_of_mem _ hk))
  apply le_antisymm _ (C.objective_nn _)
  refine hv.trans ?_
  change cost κ.m k.1 (tag κ k) ≤ 0
  rw [cost,energy_tag,he]
  simp [tag]

#print axioms objective_pl
#print axioms objective_lower
end Trace
end PL01.Family
