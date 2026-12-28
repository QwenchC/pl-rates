import Family.IPBernstein
/-! Projective error bound by adding a scaled strict reference trajectory. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

variable {ι : Type*} {a m t : ℝ} {N : ℕ} {q : ℕ → ℝ}
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
variable {d : ι → Site E} {Y : ι → ℕ → E}
variable {e : ι → Site D} {Z : ι → ℕ → D}

omit [CompleteSpace E]

def mix (t : ℝ) (x : E) (y : D) := WithLp.toLp 2 (x,t • y)

def Site.mixWith (r : Site E) (s : Site D) (t : ℝ) : Site (WithLp 2 (E × D)) :=
  ⟨mix t r.x s.x,r.val+t^2*s.val,mix t r.g s.g⟩

def mixData (t : ℝ) (d : ι → Site E) (e : ι → Site D) (i : ι) := (d i).mixWith (e i) t
def mixGrid (t : ℝ) (Y : ι → ℕ → E) (Z : ι → ℕ → D) (i : ι) (j : ℕ) :=
  mix t (Y i j) (Z i j)

omit [InnerProductSpace ℝ E] in
lemma mix_sub (t : ℝ) (x u : E) (y v : D) :
    mix t x y - mix t u v = mix t (x-u) (y-v) := by
  simp only [mix,smul_sub]
  rfl

lemma mix_inner (t : ℝ) (x u : E) (y v : D) :
    ⟪mix t x y,mix t u v⟫ = ⟪x,u⟫+t^2*⟪y,v⟫ := by
  simp [mix,WithLp.prod_inner_apply,real_inner_smul_left,real_inner_smul_right]
  ring

lemma mix_sq (t : ℝ) (x : E) (y : D) :
    ‖mix t x y‖^2 = ‖x‖^2+t^2*‖y‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using mix_inner t x x y y

omit [InnerProductSpace ℝ E] in
lemma mix_y (t : ℝ) (r : Site E) (s : Site D) :
    (r.mixWith s t).y=mix t r.y s.y := mix_sub _ _ _ _ _

lemma mix_rest (t : ℝ) (r : Site E) (s : Site D) :
    (r.mixWith s t).rest=r.rest+t^2*s.rest := by
  simp only [Site.mixWith,Site.rest,mix_sq]
  ring

lemma mix_test (m t : ℝ) (r : Site E) (s : Site D) (x : E) (y : D) :
    (r.mixWith s t).test m (mix t x y)=r.test m x+t^2*s.test m y := by
  unfold Site.test
  rw [mix_y,mix_rest,mix_sub,mix_sq]
  simp only [Site.mixWith,mix_inner]
  ring

lemma mix_dist (t : ℝ) {u : ℝ} (ha : 0 < a) (hu : 0 ≤ u)
    {r : Site E} {s : Site D} (hr : 0 ≤ r.rest) (hs : 0 ≤ s.rest)
    {x w : E} {y v : D} (h1 : ‖x-w‖ ≤ u*r.radius a) (h2 : ‖y-v‖ ≤ u*s.radius a) :
    ‖mix t x y-mix t w v‖ ≤ u*(r.mixWith s t).radius a := by
  apply le_of_sq_le_sq _ (mul_nonneg hu (Site.radius_nn _ _))
  rw [mix_sub,mix_sq,mul_pow]
  have he : ((r.mixWith s t).radius a)^2=(r.radius a)^2+t^2*(s.radius a)^2 := by
    simp only [Site.radius,mix_rest]
    rw [sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt (by positivity)]
    ring
  rw [he]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg t)]

lemma Grid.mix_with {ε : ℝ} (p : Partition ε N q) (ha : 0 < a)
    (G : Grid a m d N q Y) (H : Grid a m e N q Z) (t : ℝ) :
    Grid a m (mixData t d e) N q (mixGrid t Y Z) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    rw [mixData,mix_rest]
    exact add_nonneg (G.nn i) (mul_nonneg (sq_nonneg _) (H.nn i))
  · intro i
    rw [mixData,mix_y,mixGrid,G.tip,H.tip]
  · intro i j hj
    exact mix_dist t ha (p.delta j hj).1 (G.nn i) (H.nn i) (G.segment i j hj) (H.segment i j hj)
  · intro i j hj k
    rw [mixData,mixData,mixGrid,mix_test,mix_rest]
    linarith only [G.test i j hj k,mul_le_mul_of_nonneg_left (H.test i j hj k) (sq_nonneg t)]
  · intro hm i j
    rw [mixGrid,mixGrid,G.common hm i j,H.common hm i j]

/-- A sufficient mesh width bound. The two offset lengths from the
normalized tip compensate the quadratic loss on each segment. -/
def Graded (b : ℝ) (N : ℕ) (q : ℕ → ℝ) :=
  ∀ j < N, (q j-q (j+1))^2 ≤ b*((1-q j)+(1-q (j+1)))

lemma graded_constant (n : ℕ) :
    Graded (2/(meshSize n:ℝ)^2) (meshSize n) (knots n) := by
  intro j _
  have hp : 0 < (meshSize n:ℝ) := by unfold meshSize;positivity
  simp only [knots,Nat.cast_add,Nat.cast_one]
  field_simp
  linarith

def Strict (m c : ℝ) (e : ι → Site D) (X : ι → ℝ → D) :=
  ∀ i, ∀ u ∈ Icc (0:ℝ) 1, ∀ j,
    (e j).test m (X i u)+c*(1-u) ≤ u^2*(e i).rest

lemma Grid.cushion {ε c : ℝ} {X : ι → ℝ → D}
    (p : Partition ε N q) (G : Grid a m d N q Y) (H : Strict m c e X)
    (i j : ι) (k : ℕ) (hk : k ≤ N) (t : ℝ) :
    (q k)^2*(mixData t d e i).rest -
      (mixData t d e j).test m (mix t (Y i k) (X i (q k))) ≥ t^2*c*(1-q k) := by
  rw [mixData,mixData,mix_rest,mix_test]
  linarith only [G.test i k hk j,mul_le_mul_of_nonneg_left
    (H i _ (p.inside k hk) j) (sq_nonneg t)]

theorem Grid.inner {ε b c : ℝ} {X : ι → ℝ → D}
    (ha : 0 < a) (hm : m ≤ 0) (p : Partition ε N q) (hg : Graded b N q)
    (G : Grid a m d N q Y) (H : Walks a m e X) (h : Strict m c e X)
    (cap : ∀ i, b*((d i).rest+t^2*(e i).rest) ≤ t^2*c) :
    InnerGrid a m (mixData t d e) N q (mixGrid t Y (fun i j => X i (q j))) := by
  have he := G.mix_with p ha (H.grid p) t
  refine ⟨he,?_⟩
  intro i j hj k
  have h1 := G.cushion p h i k j hj.le t
  have h2 := G.cushion p h i k (j+1) hj t
  let z := mixGrid t Y (fun i j => X i (q j))
  have h3 := mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg ‖z i (j+1)-z i j‖)
  have h4 := mul_le_mul_of_nonneg_right (hg j hj) (he.nn i)
  have h5 := mul_le_mul_of_nonneg_right (cap i) (add_nonneg
    (sub_nonneg.mpr (p.inside j hj.le).2) (sub_nonneg.mpr (p.inside (j+1) hj).2))
  unfold Middle
  unfold z mixGrid at h3
  simp only [mixGrid,mixData,mix_rest] at h1 h2 h4 ⊢
  linarith only [h1,h2,h3,h4,h5]
