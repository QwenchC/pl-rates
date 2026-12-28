import Family.IPCross
/-! Finite mesh tests of linear size in the number of segments. -/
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
variable {t : ℝ} {N : ℕ} {q : ℕ → ℝ} {Y : ι → ℕ → E}

/-- Values beyond N are unused. -/
structure Partition (t : ℝ) (N : ℕ) (q : ℕ → ℝ) : Prop where
  start : q 0 = 1
  stop : q N = 0
  inside : ∀ j ≤ N, q j ∈ Icc (0:ℝ) 1
  delta : ∀ j < N, q j - q (j+1) ∈ Icc (0:ℝ) t

/-- Only consecutive displacements. For m<0 all zero endpoints must coincide. -/
structure Grid (a m : ℝ) (d : ι → Site E) (N : ℕ) (q : ℕ → ℝ) (Y : ι → ℕ → E) : Prop where
  nn : ∀ i, 0 ≤ (d i).rest
  tip : ∀ i, Y i 0 = (d i).y
  segment : ∀ i, ∀ j < N, ‖Y i (j+1)-Y i j‖ ≤ (q j-q (j+1))*(d i).radius a
  test : ∀ i, ∀ j ≤ N, ∀ l, (d l).test m (Y i j) ≤ (q j)^2*(d i).rest
  common : m < 0 → ∀ i j, Y i N = Y j N

namespace Partition
variable (p : Partition t N q)

include p in
lemma crossing (u : ℝ) : ∃ j, j ≤ N ∧ q j ≤ max u 0 :=
  ⟨N,le_rfl,p.stop.trans_le (le_max_right _ _)⟩

def cut (u : ℝ) := Nat.find (p.crossing u)

lemma cut_bound (u : ℝ) : p.cut u ≤ N := (Nat.find_spec (p.crossing u)).1

lemma cut_le {u : ℝ} (hu : 0 ≤ u) : q (p.cut u) ≤ u := by
  have h : q (p.cut u) ≤ max u 0 := (Nat.find_spec (p.crossing u)).2
  rwa [max_eq_left hu] at h

lemma minimal {u : ℝ} {j : ℕ} (hj : j ≤ N) (h : q j ≤ u) : p.cut u ≤ j :=
  Nat.find_min' (p.crossing u) ⟨hj,h.trans (le_max_left _ _)⟩

lemma one : p.cut 1 = 0 := Nat.eq_zero_of_le_zero (p.minimal (Nat.zero_le _) p.start.le)

lemma cut_anti {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) : p.cut v ≤ p.cut u :=
  p.minimal (p.cut_bound _) ((p.cut_le hu).trans hv)

lemma close (ht : 0 < t) {u : ℝ} (hu : u ≤ 1) : u-t ≤ q (p.cut u) := by
  have hN := p.cut_bound u
  generalize he : p.cut u = j at hN ⊢
  cases j with
  | zero => rw [p.start];linarith
  | succ k =>
    have hk : k < N := hN
    have h : u ≤ q k := by
      by_contra! h
      have h1 := p.minimal hk.le h.le
      omega
    linarith only [h,(p.delta k hk).2]
end Partition

omit [CompleteSpace E] in
lemma Grid.travel (H : Grid a m d N q Y) (i : ι) {j k : ℕ} (h : j ≤ k) (hk : k ≤ N) :
    ‖Y i k-Y i j‖ ≤ (q j-q k)*(d i).radius a := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hl : k < N := hk
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Y i k) _).trans ?_
    linarith only [ih hl.le,H.segment i k hl]

omit [CompleteSpace E] in
lemma Walks.grid (p : Partition t N q) (H : Walks a m d X) :
    Grid a m d N q (fun i j => X i (q j)) := by
  refine ⟨H.nn,fun i => by rw [p.start,H.tip],?_,
    fun i j h => H.test i _ (p.inside j h),?_⟩
  · intro i j h
    have hh := H.travel i _ (p.inside (j+1) h) _ (p.inside j h.le)
    rwa [abs_sub_comm,abs_of_nonneg (p.delta j h).1] at hh
  · intro hm i j
    rw [p.stop,H.common hm]

omit [CompleteSpace E] in
lemma Grid.rough (ha : 0 < a) (hm : m ≤ 0) (ht : 0 < t)
    (p : Partition t N q) (H : Grid a m d N q Y) :
    Rough a m t d (fun i u => Y i (p.cut u)) := by
  refine ⟨H.nn,fun i => by rw [p.one,H.tip],?_,?_,?_⟩
  · intro i u v hu hv hv'
    refine (H.travel i (p.cut_anti hu hv) (p.cut_bound u)).trans ?_
    apply mul_le_mul_of_nonneg_right _ ((d i).radius_nn a)
    unfold slackLength
    linarith only [p.cut_le (hu.trans hv),p.close ht (hv.trans hv'),
      mul_nonneg (mul_pos ha ht).le (sub_nonneg.mpr hv),sqrt_nonneg (a*t)]
  · intro i u hu j
    apply (H.test i _ (p.cut_bound u) j).trans
    have h1 : q (p.cut u)*(d i).radius a ≤ u*(d i).radius a+t :=
      (mul_le_mul_of_nonneg_right (p.cut_le hu.1) ((d i).radius_nn a)).trans
        (le_add_of_nonneg_right ht.le)
    have h2 := pow_le_pow_left₀
      (mul_nonneg (p.inside _ (p.cut_bound u)).1 ((d i).radius_nn a)) h1 2
    rw [mul_pow] at h2
    rw [← Site.height ha (H.nn i)]
    linarith only [mul_le_mul_of_nonneg_left h2 ha.le]
  · intro i j
    have h : 0 ≤ 4*a*t^2 := by positivity
    rcases hm.eq_or_lt with hz | hm'
    · simpa [hz]
    have he (k : ι) : Y k (p.cut 0) = Y k N := by
      have h1 := H.travel k (p.cut_bound 0) le_rfl
      have h2 : q (p.cut 0) = 0 := (p.cut_le le_rfl).antisymm
        (p.inside _ (p.cut_bound 0)).1
      rw [p.stop,h2,sub_self,zero_mul] at h1
      exact (sub_eq_zero.mp (norm_le_zero_iff.mp h1)).symm
    simpa only [he,H.common hm' i j,sub_self,norm_zero,zero_pow (by decide : 2≠0),mul_zero]

theorem mesh_iff [Nonempty ι] (ha : 0 < a) (hm : m ≤ 0) (hs : 0 ≤ a+m) (d : ι → Site E)
    (N : ℕ → ℕ) (q : ℕ → ℕ → ℝ) (part : ∀ n, Partition (time n) (N n) (q n)) :
    (∃ F : Smooth E, Realizes F (a/(1+a)) (-m/(1-m)) (range d)) ↔
      ∀ n : ℕ, ∃ Y, Grid a m d (N n) (q n) Y := by
  rw [walks_iff ha hm hs]
  refine ⟨fun ⟨X,hX⟩ n => ⟨_,hX.grid (part n)⟩,?_⟩
  intro h
  choose Y hY using h
  exact rough_limit ha hm _ (fun n => (hY n).rough ha hm (time_pos n) (part n))

def meshSize (n : ℕ) := 2*(n+2)
def knots (n j : ℕ) : ℝ := 1-((j:ℝ)/(meshSize n:ℝ))^2

lemma graded (n : ℕ) : Partition (time n) (meshSize n) (knots n) := by
  have hn : (meshSize n:ℝ) = 2*((n:ℝ)+2) := by simp [meshSize]
  have hp : 0 < (meshSize n:ℝ) := by rw [hn];positivity
  refine ⟨by simp [knots],by simp [knots,hp.ne'],?_,?_⟩
  · intro j hj
    have h : (j:ℝ) ≤ (meshSize n:ℝ) := by exact_mod_cast hj
    unfold knots
    refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (sq_nonneg _)⟩
    rw [div_pow,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by positivity) h 2
  · intro j hj
    have h : (j:ℝ)+1 ≤ (meshSize n:ℝ) := by exact_mod_cast hj
    have ht : time n = 2/(meshSize n:ℝ) := by
      rw [time,hn];field_simp
    simp only [knots,Nat.cast_add,Nat.cast_one,ht,mem_Icc]
    constructor <;> field_simp <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) j]

theorem graded_iff [Nonempty ι] {p ℓ : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hl : 0 ≤ ℓ) (hle : ℓ ≤ p) (d : ι → Site E) :
    (∃ F : Smooth E, Realizes F p ℓ (range d)) ↔
      ∀ n : ℕ, ∃ Y, Grid (p/(1-p)) (-ℓ/(1-ℓ)) d (meshSize n) (knots n) Y := by
  have h1 := sub_pos.mpr hp'
  have h2 := sub_pos.mpr (hle.trans_lt hp')
  have h3 : -ℓ/(1-ℓ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le
  have h4 : 0 ≤ p/(1-p)+-ℓ/(1-ℓ) := by field_simp;linarith
  have h := mesh_iff (div_pos hp h1) h3 h4 d _ _ graded
  rw [show p/(1-p)/(1+p/(1-p))=p by field_simp;ring,
    show -(-ℓ/(1-ℓ))/(1- -ℓ/(1-ℓ))=ℓ by field_simp;ring] at h
  exact h
