import Family.ACritical
/-! Reduction to the finite-dimensional space spanned by the wall normals. -/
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


def ambient (g : ι → E) := span ℝ (range g)
def reduced (g : ι → E) (i : ι) : ambient g :=
  ⟨g i,subset_span (mem_range_self _)⟩

instance ambient_finite (g : ι → E) : FiniteDimensional ℝ (ambient g) :=
  FiniteDimensional.span_of_finite ℝ (finite_range g)

theorem reduction (g : ι → E) (H : ι → ℝ) (b : ℝ) :
    (∃ D, Possible g H b D) ↔ ∃ D, Possible (reduced g) H b D := by
  let K := ambient g
  constructor
  · rintro ⟨D,⟨e,hl⟩,hw⟩
    let P := K.orthogonalProjectionOnto
    refine ⟨fun r => P (D r),⟨by simp [e],?_⟩,?_⟩
    · intro s hs t ht he
      rw [←map_sub]
      exact (K.norm_orthogonalProjectionOnto_apply_le _).trans (hl s hs t ht he)
    intro t ht i
    have hg : g i ∈ K := (reduced g i).property
    have e1 := K.starProjection_inner_eq_zero (D t) _ hg
    rw [real_inner_comm,inner_sub_right] at e1
    change H i ≤ t^2/2+⟪g i,K.starProjection (D t)⟫
    rw [←sub_eq_zero.mp e1]
    exact hw _ ht i
  rintro ⟨D,⟨e,hl⟩,hw⟩
  refine ⟨fun r => (D r:E),⟨by simp [e],?_⟩,?_⟩
  · exact fun s hs t ht he => hl s hs t ht he
  exact fun t ht i => hw t ht i

theorem reduced_test (g : ι → E) (H : ι → ℝ) (hb : 0 ≤ b) :
    (∃ D, Possible g H b D) ↔ Test (reduced g) H b := by
  rw [reduction,formula_iff _ _ hb,finite_test]

def reach (a : ℝ) (d : Site E) := a*d.radius a

def start (b r : ℝ) := 1-(b-r)/b

lemma start_range (ht : t ∈ Icc 0 b) : start b t ∈ Icc (0:ℝ) 1 ∧
    start b t*b=t := by
  rcases (ht.1.trans ht.2).eq_or_lt with h|h
  · have e := ht.1.antisymm (ht.2.trans h.ge)
    simp [start,←e,←h]
  refine ⟨⟨sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith only [ht.1])),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr ht.2) h.le)⟩,?_⟩
  unfold start
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
lemma reach_nn (ha : 0 < a) (d : Site E) : 0 ≤ reach a d :=
  mul_nonneg ha.le (d.radius_nn _)

omit [InnerProductSpace ℝ E] in
lemma reach_eq {d : Site E} (ha : 0 < a) (hn : 0 ≤ d.rest) (r : ℝ) :
    (r*reach a d)^2/2=a*(r^2*d.rest) := by
  have e := Site.height ha hn
  unfold reach
  linarith only [congrArg (fun x => a*r^2*x) e]

def gradients (d : ι → Site E) (j : ι) := (d j).g
def targets (a : ℝ) (d : ι → Site E) (i j : ι) := a*(d j).test 0 (d i).y

lemma conversion (ha : 0 < a) (v w : Site E) (hn : 0 ≤ v.rest)
    (z : E) (u : ℝ) :
    a*w.test 0 v.y ≤ (u*reach a v)^2/2+⟪w.g,a • (v.y-z)⟫ ↔
    w.test 0 z ≤ u^2*v.rest := by
  rw [reach_eq ha hn,real_inner_smul_right,←mul_add,mul_le_mul_iff_right₀ ha,
    ←PairTest.translate v w z]
  constructor <;> intro h <;> linarith only [h]

variable {d' : ι → Site E} {X : ι → ℝ → E}

omit [Fintype ι] in
lemma forward (ha : 0 < a) (h : Walks a 0 d' X) (i : ι) :
    ∃ D, Possible (gradients d') (targets a d' i) (reach a (d' i)) D := by
  let v := d' i
  let b := reach a v
  let Y (t : ℝ) := X i (start b t)
  refine ⟨fun t => a • (v.y-Y t),⟨?_,?_⟩,?_⟩
  · dsimp only [v,Y,b]
    simp [start,h.tip]
  · intro s hs t ht hst
    obtain ⟨hs₁,hs₂⟩ := start_range hs
    obtain ⟨ht₁,ht₂⟩ := start_range ht
    rw [←smul_sub,sub_sub_sub_cancel_left,norm_smul_of_nonneg ha.le]
    apply (mul_le_mul_of_nonneg_left (h.travel i _ ht₁ _ hs₁) ha.le).trans
    change a*(|start b t-start b s| * v.radius a) ≤ t-s
    calc
      _ = |(start b t-start b s)*b| := by
        rw [abs_mul,abs_of_nonneg (reach_nn ha v)]
        unfold b reach;ring
      _ ≤ t-s := by rw [sub_mul,ht₂,hs₂,abs_of_nonneg (sub_nonneg.mpr hst)]
  intro t ht j
  obtain ⟨hr,he⟩ := start_range ht
  have e := (conversion ha v (d' j) (h.nn i) (Y t) (start b t)).mpr (h.test i _ hr j)
  rw [he] at e
  exact e

omit [InnerProductSpace ℝ E] in
lemma Traced.short (h : Traced D b) (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) :
    ‖D s-D t‖ ≤ |s-t| := by
  rcases le_total s t with e|e
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]
    exact h.2 _ hs _ ht e
  rw [norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr e)]
  exact h.2 _ ht _ hs e

omit [Fintype ι] in
lemma backward (ha : 0 < a) (hn : ∀ i,0 ≤ (d' i).rest)
    (h : ∀ i,∃ D, Possible (gradients d') (targets a d' i) (reach a (d' i)) D) :
    ∃ X, Walks a 0 d' X := by
  choose D hd using h
  let b (i : ι) := reach a (d' i)
  let X (i : ι) (r : ℝ) := (d' i).y-a⁻¹ • D i (r*b i)
  have hi (i : ι) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : r*b i ∈ Icc 0 (b i) :=
    ⟨mul_nonneg hr.1 (reach_nn ha _),mul_le_of_le_one_left (reach_nn ha _) hr.2⟩
  refine ⟨X,hn,?_,?_,?_,fun he => False.elim (lt_irrefl _ he)⟩
  · intro i
    unfold X b
    rw [one_mul,(hd i).1.1,smul_zero,sub_zero]
  · intro i s hs t ht
    unfold X
    rw [sub_sub_sub_cancel_left,←smul_sub,norm_smul_of_nonneg (inv_nonneg.mpr ha.le)]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((hd i).1.short (hi _ _ ht) (hi _ _ hs)) (inv_nonneg.mpr ha.le))
    rw [←sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (reach_nn ha (d' i))]
    unfold reach
    apply le_of_eq
    field_simp
  intro i r hr j
  rw [←conversion ha _ _ (hn i),show a • ((d' i).y-X i r)=D i (r*b i) by
    unfold X;rw [sub_sub_cancel,smul_inv_smul₀ ha.ne']]
  exact (hd i).2 _ (hi _ _ hr) j

def Points (a : ℝ) (d : ι → Site E) : Prop :=
  (∀ i,0 ≤ (d i).rest) ∧
    ∀ i, Test (reduced (gradients d)) (targets a d i) (reach a (d i))

end Arcs

open Arcs
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For convex, globally PL data this is a finite formula using only scalar algebra,
inner products, square roots and circular arcs. All auxiliary vectors are in the
finite-dimensional span of the input gradients. -/
theorem finite_interpolation {p : ℝ} (hp : 0 < p) (hp' : p < 1) (d : ι → Site E) :
    (∃ F : Smooth E, Realizes F p 0 (range d)) ↔ Points (p/(1-p)) d := by
  let a := p/(1-p)
  have hh := sub_pos.mpr hp'
  have ha : 0 < a := div_pos hp hh
  have h := walks_iff ha (m:=0) le_rfl (by simpa using ha.le) d
  have e : a/(1+a)=p := by unfold a;field_simp;ring
  rw [e,neg_zero,zero_div] at h
  rw [h]
  constructor
  · rintro ⟨X,hx⟩
    refine ⟨hx.nn,fun i => ?_⟩
    exact (reduced_test _ _ (reach_nn ha _)).mp (forward ha hx i)
  rintro ⟨he,ht⟩
  exact backward ha he fun i => (reduced_test _ _ (reach_nn ha _)).mpr (ht i)
