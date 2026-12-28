import Family.ATravel
/-! At most one extra evaluation per wall on a segment. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp
namespace Arcs
open Module Submodule
variable {ι : Type*} [Fintype ι] {g : ι → E} {I J : Finset ι}
variable {a b c d r s t z : ℝ} {x y q : E} {U : ℝ → E} {Z : ℝ → ℝ}

omit [CompleteSpace E]
open scoped Classical
variable {S : Finset ℝ} {w : ℝ → ℝ} {B : ℝ → ι → ℝ}
variable {T : Set ℝ} {D : ℝ → E} {H : ι → ℝ} {ε : ℝ}


def level (q A g x : E) (s t : ℝ) : ℝ := t^2/2+⟪g,plot q A x s t⟫

def root (c d k : ℝ) := |d|/√(c^2+(k*d)^2)

def sample (q A g : E) :=
  root (1-⟪g,q⟫) ⟪g,A⟫ ‖q‖



variable {A w : E}

lemma level_deriv (q A w x : E) (hs : 0 ≤ s) (ht : ‖q‖*t ≤ 1) (hr : r ∈ Ioo s t) :
    HasDerivAt (level q A w x s)
      ((1-⟪w,q⟫)*r-⟪w,A⟫*PairTest.ordinate (‖q‖*r)) r := by
  have hk : ‖q‖*r < 1 := by
    rcases (norm_nonneg q).eq_or_lt with e|e
    · rw [←e,zero_mul];exact zero_lt_one
    exact (mul_lt_mul_of_pos_left hr.2 e).trans_le ht
  have h1 := HasDerivAt.inner ℝ (hasDerivAt_const r w)
    ((track_deriv q A (hs.trans_lt hr.1) hk).const_sub (x+track q A s))
  have h2 : HasDerivAt (fun r : ℝ => r^2/2) r r := by
    convert! ((hasDerivAt_id' r).pow 2).div_const 2 using 1;ring
  convert! h2.add h1 using 1
  rw [inner_zero_left,inner_neg_right,speed,inner_add_right,real_inner_smul_right,
    real_inner_smul_right]
  ring

lemma level_cont (q A w x : E) (s : ℝ) : Continuous (level q A w x s) := by
  have ht := track_fixed q A
  unfold level plot
  fun_prop

lemma candidate {k : ℝ} (hk : 0 ≤ k) (hr : 0 < r) (ht : k*r ≤ 1)
    (he : c*r-d*PairTest.ordinate (k*r)=0) :
    (c=0 ∧ d=0) ∨ r=root c d k := by
  by_cases h : d=0
  · rw [h,zero_mul,sub_zero] at he
    exact .inl ⟨(mul_eq_zero.mp he).resolve_right hr.ne',h⟩
  have hs : 0 ≤ 1-(k*r)^2 := by nlinarith only [ht,mul_nonneg hk hr.le]
  have h' : r^2*(c^2+(k*d)^2)=d^2 := by
    have e := congrArg (fun z : ℝ => z^2) (sub_eq_zero.mp he)
    rw [mul_pow,mul_pow,PairTest.ordinate,sq_sqrt hs] at e
    linarith only [e]
  have hh : 0 < c^2+(k*d)^2 :=
    pos_of_mul_pos_right (by rw [h'];exact sq_pos_of_ne_zero h) (sq_nonneg _)
  right
  rw [root,eq_div_iff (sqrt_pos_of_pos hh).ne']
  apply (sq_eq_sq₀ (by positivity) (abs_nonneg _)).mp
  rw [mul_pow,sq_abs,sq_sqrt hh.le,h']

lemma level_flat (he : 1-⟪w,q⟫=0 ∧ ⟪w,A⟫=0) (x : E) (s t : ℝ) :
    level q A w x s t = level q A w x s s := by
  simp only [level,plot,track,inner_sub_right,inner_add_right,real_inner_smul_right,
    he.2,←sub_eq_zero.mp he.1]
  ring

def Checks (q A w x : E) (s t z : ℝ) : Prop :=
  z ≤ level q A w x s s ∧ z ≤ level q A w x s t ∧
    (sample q A w ∈ Ioo s t → z ≤ level q A w x s (sample q A w))

theorem Checks.iff (hs : 0 ≤ s) (hst : s ≤ t) (ht : ‖q‖*t ≤ 1) :
    (∀ r ∈ Icc s t,z ≤ level q A w x s r) ↔ Checks q A w x s t z := by
  refine ⟨fun h => ⟨h _ (left_mem_Icc.mpr hst),h _ (right_mem_Icc.mpr hst),
    fun he => h _ (Ioo_subset_Icc_self he)⟩,?_⟩
  intro h r hr
  let f := level q A w x s
  obtain ⟨u,hu,he⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hst)
    (level_cont q A w x s).continuousOn
  apply le_trans _ (show f u ≤ f r from he hr)
  rcases hu.1.eq_or_lt with e|e
  · rw [←e];exact h.1
  rcases hu.2.eq_or_lt with e'|e'
  · rw [e'];exact h.2.1
  have hd := (he.isLocalMin (Icc_mem_nhds e e')).hasDerivAt_eq_zero
    (level_deriv q A w x hs ht ⟨e,e'⟩)
  rcases candidate (norm_nonneg _) (hs.trans_lt e)
    ((mul_le_mul_of_nonneg_left e'.le (norm_nonneg q)).trans ht) hd with h0|h1
  · exact h.1.trans_eq (level_flat h0 x s u).symm
  exact (show u=sample q A w from h1).symm ▸ h.2.2
    (show sample q A w ∈ Ioo s t from (show u=sample q A w from h1) ▸ (show u ∈ Ioo s t from ⟨e,e'⟩))

def Audit (g : ι → E) (H : ι → ℝ) (s t : ℝ) (x y : E) :=
  ∃ I : Finset ι, ∃ A : E, DataArc (normal g I) A x y s t ∧
    ∀ i, Checks (normal g I) A (g i) x s t (H i)

omit [Fintype ι] in
theorem audit_iff (hs : 0 ≤ s) (hst : s ≤ t) :
    Single g H s t x y ↔ Audit g H s t x y := by
  constructor
  · rintro ⟨I,A,h,he⟩
    exact ⟨I,A,h,fun i => (Checks.iff hs hst h.2.2.1).mp (fun r hr => he r hr i)⟩
  rintro ⟨I,A,h,he⟩
  exact ⟨I,A,h,fun r hr i => (Checks.iff hs hst h.2.2.1).mpr (he i) r hr⟩

def Tree (g : ι → E) (H : ι → ℝ) (b : ℝ) : ℕ → ℝ → ℝ → E → E → Prop
  | 0,s,t,x,y => s=t ∧ x=y ∧ At g H s x
  | k+1,s,t,x,y => (s=t ∧ x=y ∧ At g H s x) ∨ ∃ u v m n, s ≤ u ∧ u ≤ v ∧ v ≤ t ∧
      ‖m‖ ≤ b ∧ ‖n‖ ≤ b ∧ Tree g H b k s u x m ∧ Audit g H u v m n ∧ Tree g H b k v t n y


omit [Fintype ι] in
lemma tree_iff {k : ℕ} (hs : 0 ≤ s) : Route g H b k s t x y ↔ Tree g H b k s t x y := by
  induction k generalizing s t x y with
  | zero => rfl
  | succ k ih =>
    rw [Route,Tree]
    apply or_congr_right
    constructor
    · rintro ⟨u,v,m,n,h1,h2,h3,h4,h5,h6,h7,h8⟩
      exact ⟨u,v,m,n,h1,h2,h3,h4,h5,(ih hs).mp h6,(audit_iff (hs.trans h1) h2).mp h7,
        (ih ((hs.trans h1).trans h2)).mp h8⟩
    rintro ⟨u,v,m,n,h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨u,v,m,n,h1,h2,h3,h4,h5,(ih hs).mpr h6,(audit_iff (hs.trans h1) h2).mpr h7,
      (ih ((hs.trans h1).trans h2)).mpr h8⟩

def Test (g : ι → E) (H : ι → ℝ) (b : ℝ) : Prop :=
  ∃ x, Tree g H b (2^Fintype.card ι) 0 b x 0

theorem finite_test (g : ι → E) (H : ι → ℝ) :
    Formula g H b ↔ Test g H b :=
  exists_congr fun _ => tree_iff le_rfl
