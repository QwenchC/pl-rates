import Family.IPSplit
/-! The independent Lipschitz path criterion: sufficiency. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {a m : ℝ} {S : Set (Site E)} {K : Set (E × ℝ)} {F : Smooth E}
variable {ι : Type*} {d : ι → Site E} {X : ι → ℝ → E}

def Site.radius (s : Site E) (a : ℝ) := √(2*s.rest/a)
def Site.test (s : Site E) (m : ℝ) (z : E) :=
  s.rest+⟪s.g,z-s.y⟫-m/2*‖z-s.y‖^2

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma Site.radius_nn (s : Site E) (a : ℝ) : 0 ≤ s.radius a := sqrt_nonneg _

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma Site.height {s : Site E} (ha : 0 < a) (hr : 0 ≤ s.rest) :
    a*(s.radius a)^2/2 = s.rest := by
  rw [radius,sq_sqrt (by positivity)]
  field_simp

/-- Data in their original space. For m=0 the initial points may all differ. -/
structure Walks (a m : ℝ) (d : ι → Site E) (X : ι → ℝ → E) : Prop where
  nn : ∀ i, 0 ≤ (d i).rest
  tip : ∀ i, X i 1 = (d i).y
  travel : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
    ‖X i u-X i v‖ ≤ |u-v| * (d i).radius a
  test : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, ∀ j, (d j).test m (X i u) ≤ u^2*(d i).rest
  common : m < 0 → ∀ i j, X i 0 = X j 0

def node (m : ℝ) (d : ι → Site E) (X : ι → ℝ → E) (i : ι) (u : ℝ) : E × ℝ :=
  (X i u,u^2*(d i).rest + m/2*‖X i u‖^2)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma node_energy (m : ℝ) (d : ι → Site E) (X : ι → ℝ → E) (i : ι) (u : ℝ) :
    energy m (node m d X i u) = u^2*(d i).rest := by simp [energy,node]

lemma factor_lower {t : ℝ} (ha : 0 < a) (hm : m ≤ 1/2) (hs : 0 ≤ a+m)
    (ht : 0 < t) (ht' : t < 1) : 1/(1+a*t) ≤ factor a m t := by
  rw [factor,div_le_div_iff₀ (by positivity) (den_pos ha hm ht ht')]
  unfold denominator
  linarith only [mul_nonneg (mul_nonneg ha.le hs) (sq_nonneg t)]

lemma shrink {u t e r l : ℝ} (ha : 0 < a) (hm : m ≤ 1/2) (hs : 0 ≤ a+m)
    (ht : 0 < t) (ht' : t < 1) (hr : 0 ≤ e) (he : a*r^2/2=e)
    (hl : 0 ≤ l) (hd : l ≤ |u/(1+a*t)-u| * r) :
    (u/(1+a*t))^2*e + l^2/(2*t) ≤ factor a m t * (u^2*e) := by
  have h1 := pow_le_pow_left₀ hl hd 2
  rw [mul_pow,sq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_right (factor_lower ha hm hs ht ht')
    (show 0 ≤ u^2*e by positivity)
  apply le_trans _ h2
  rw [← he]
  field_simp at h1 ⊢
  linarith only [h1]

def bundle (m : ℝ) (d : ι → Site E) (X : ι → ℝ → E) : Set (E × ℝ) :=
  {v | ∃ i u, u ∈ Icc (0:ℝ) 1 ∧ node m d X i u = v}

omit [CompleteSpace E] in
lemma Walks.base (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (H : Walks a m d X) (i j : ι) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    -m/2*‖X i u-X j 0‖^2 ≤ u^2*(d i).rest := by
  rcases hm.eq_or_lt with hz | h
  · rw [hz]
    simpa using mul_nonneg (sq_nonneg u) (H.nn i)
  have h1 := H.travel i u hu 0 (left_mem_Icc.mpr zero_le_one)
  rw [sub_zero,abs_of_nonneg hu.1,H.common h i j] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h2
  rw [← Site.height ha (H.nn i)]
  linarith only [mul_le_mul_of_nonneg_left h2 ha.le,
    mul_nonneg hs (sq_nonneg ‖X i u-X j 0‖)]

omit [CompleteSpace E] in
lemma Walks.sprouts (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (H : Walks a m d X) (j : ι) :
    Sprouts a m (range d) (bundle m d X) (X j 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨i,1,right_mem_Icc.mpr zero_le_one,?_⟩
    simp [node,H.tip,Site.lift]
  · rintro _ ⟨i,u,hu,rfl⟩
    rw [node_energy]
    exact H.base ha hm hs i j hu
  · rintro _ ⟨k,rfl⟩
    rw [support_iff]
    rintro _ ⟨i,u,hu,rfl⟩
    rw [Site.energy_lift,node_energy]
    exact H.test i u hu k
  · rintro _ ⟨i,u,hu,rfl⟩ n
    let v := u/(1+a*time n)
    have ht := time_pos n
    have hv : v ∈ Icc (0:ℝ) 1 := by
      refine ⟨div_nonneg hu.1 (by positivity),?_⟩
      rw [show v=u/(1+a*time n) from rfl,div_le_iff₀ (by positivity)]
      linarith only [hu.2,mul_pos ha ht]
    refine ⟨_,⟨i,v,hv,rfl⟩,?_⟩
    rw [Next,node_energy,node_energy]
    exact shrink ha (by linarith) hs ht (time_lt n) (H.nn i) (Site.height ha (H.nn i))
      (norm_nonneg _) (H.travel i v hv u hu)

theorem Walks.sufficient [Nonempty ι] (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m)
    (H : Walks a m d X) :
    ∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) (range d) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (interpolation ha (by linarith) (range_nonempty d)).mpr
    ⟨_,(H.sprouts ha hm hs j).complete ha hm hs⟩
