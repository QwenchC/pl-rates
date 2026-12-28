import Mathlib
/-!
A convex set of lifted data (y,c) represents the weakly convex cost
c - m ‖y‖²/2. We only need the lowest height over each base point.
-/
open Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def energy (m : ℝ) (u : E × ℝ) : ℝ := u.2 - m / 2 * ‖u.1‖ ^ 2

def cost (m : ℝ) (x : E) (u : E × ℝ) : ℝ :=
  energy m u + ‖x - u.1‖ ^ 2 / 2

def Support (S : Set (E × ℝ)) (m : ℝ) (u : E × ℝ) (g : E) : Prop :=
  ∀ v ∈ S, u.2 + ⟪g + m • u.1, v.1 - u.1⟫ ≤ v.2

theorem Support.weak {S : Set (E × ℝ)} {m : ℝ} {u : E × ℝ} {g : E}
    (h : Support S m u g) {v : E × ℝ} (hv : v ∈ S) :
    energy m u + ⟪g, v.1 - u.1⟫ - m / 2 * ‖v.1 - u.1‖ ^ 2 ≤ energy m v := by
  have hh := h v hv
  rw [inner_add_left, real_inner_smul_left, inner_sub_right (𝕜 := ℝ) u.1,
    real_inner_self_eq_norm_sq, real_inner_comm v.1 u.1] at hh
  unfold energy
  rw [norm_sub_sq_real]
  linarith

lemma along_line {L C : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * L + t ^ 2 * C) :
    0 ≤ L := by
  have lim : Tendsto (fun t : ℝ => L + t * C) (𝓝[>] 0) (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).add
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (tendsto_const_nhds (x := C)) :
       Tendsto (fun t : ℝ => id t * C) (𝓝[>] 0) (𝓝 (0 * C)))
  apply ge_of_tendsto lim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  apply nonneg_of_mul_nonneg_right _ ht.1
  nlinarith only [h t ht.1 ht.2]

theorem support_of_min {S : Set (E × ℝ)} {m : ℝ} {x : E} {u : E × ℝ}
    (hS : Convex ℝ S) (hu : u ∈ S) (hc : IsMinOn (cost m x) S u) :
    Support S m u (x - u.1) := by
  intro v hv
  rw [← sub_nonneg]
  apply along_line (C := (1-m) / 2 * ‖v.1-u.1‖^2)
  intro t ht ht'
  have hx := isMinOn_iff.mp hc _ (hS hu hv (sub_nonneg.mpr ht') ht.le (sub_add_cancel 1 t))
  change cost m x u ≤ cost m x ((1-t) • u + t • v) at hx
  have ee : (1-t) • u + t • v =
      (u.1 + t • (v.1-u.1), u.2 + t * (v.2-u.2)) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst]
      module
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  rw [ee] at hx
  simp only [cost, energy, sub_add_eq_sub_sub, norm_add_sq_real,
    norm_sub_sq_real (x - u.1), real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht] at hx
  rw [inner_add_left, real_inner_smul_left]
  linarith only [hx]

theorem cost_strong {S : Set (E × ℝ)} {m : ℝ} {x : E} {u : E × ℝ}
    (hs : Support S m u (x - u.1)) {v : E × ℝ} (hv : v ∈ S) :
    cost m x u + (1-m) / 2 * ‖v.1-u.1‖^2 ≤ cost m x v := by
  have he := hs.weak hv
  unfold cost
  rw [show x - v.1 = x - u.1 - (v.1-u.1) by abel, norm_sub_sq_real (x-u.1)]
  linarith

theorem norm_gap {S : Set (E × ℝ)} {m : ℝ} {x y : E} {u v : E × ℝ}
    (hm : m ≤ 1/2) (hu : u ∈ S) (hv : v ∈ S)
    (hx : Support S m u (x-u.1)) (hy : Support S m v (y-v.1)) :
    ‖(x-u.1) - (y-v.1)‖ ≤ ‖x-y‖ := by
  have h := add_le_add (hx v hv) (hy u hu)
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm v.1 u.1] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [show x-u.1-(y-v.1) = x-y-(u.1-v.1) by abel, norm_sub_sq_real]
  have hp := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg ‖u.1-v.1‖)
  simp only [inner_sub_left,inner_sub_right,norm_sub_sq_real,
    real_inner_comm v.1 u.1] at hp ⊢
  linarith only [hp,h]

theorem cone_estimate {S : Set (E × ℝ)} {m : ℝ} {x y : E} {u v : E × ℝ}
    (hu : u ∈ S) (hy : IsMinOn (cost m y) S v) :
    cost m y v ≤ cost m x u + ⟪x-u.1,y-x⟫ + ‖y-x‖^2/2 := by
  apply (isMinOn_iff.mp hy u hu).trans
  unfold cost
  rw [show y-u.1 = (x-u.1)+(y-x) by abel,norm_add_sq_real]
  linarith

theorem grad_of_cones [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (lip : ∀ x y, ‖g x - g y‖ ≤ ‖x-y‖)
    (cone : ∀ x y, f y ≤ f x + ⟪g x,y-x⟫ + ‖y-x‖^2/2) (x : E) :
    HasGradientAt f (g x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c/2, by positivity, ?_⟩
  intro h hd
  rw [dist_zero_right] at hd
  have up := cone x (x+h)
  have lo := cone (x+h) x
  have hs := lip (x+h) x
  rw [add_sub_cancel_left] at up hs
  rw [show x-(x+h) = -h by abel, inner_neg_right, norm_neg] at lo
  have hh := (abs_real_inner_le_norm (g (x+h)-g x) h).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg h))
  rw [inner_sub_left] at hh
  have hh' := (abs_le.mp hh).1
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [norm_nonneg h]


/-- Any convex lift with attained proximal minima, also allowing a bounded cap. -/
structure Lift (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  S : Set (E × ℝ)
  m : ℝ
  cap : m ≤ 1/2
  cvx : Convex ℝ S
  att : ∀ x : E, ∃ u ∈ S, IsMinOn (cost m x) S u

namespace Lift

variable (M : Lift E)

def pt (x : E) := (M.att x).choose
def value (x : E) := cost M.m x (M.pt x)
def grad (x : E) := x-(M.pt x).1

theorem mem (x : E) : M.pt x ∈ M.S := (M.att x).choose_spec.1
theorem minimal (x : E) : IsMinOn (cost M.m x) M.S (M.pt x) := (M.att x).choose_spec.2

theorem support (x : E) : Support M.S M.m (M.pt x) (M.grad x) :=
  support_of_min M.cvx (M.mem x) (M.minimal x)

theorem lip (x y : E) : ‖M.grad x - M.grad y‖ ≤ ‖x-y‖ :=
  norm_gap M.cap (M.mem x) (M.mem y) (M.support x) (M.support y)

theorem cone (x y : E) :
    M.value y ≤ M.value x + ⟪M.grad x,y-x⟫ + ‖y-x‖^2/2 :=
  cone_estimate (M.mem x) (M.minimal y)

theorem gradient [CompleteSpace E] (x : E) : HasGradientAt M.value (M.grad x) x :=
  grad_of_cones M.lip M.cone x

theorem hit (x : E) {u : E × ℝ} (hu : u ∈ M.S)
    (hg : Support M.S M.m u (x-u.1)) :
    M.grad x = x-u.1 ∧ M.value x = cost M.m x u := by
  have h := cost_strong hg (M.mem x)
  have h' := isMinOn_iff.mp (M.minimal x) u hu
  have hp : 0 < (1-M.m)/2 := by linarith [M.cap]
  have nz : ‖(M.pt x).1-u.1‖^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hp
    linarith
  have eq : (M.pt x).1 = u.1 := sub_eq_zero.mp (norm_eq_zero.mp
    (by nlinarith [norm_nonneg ((M.pt x).1-u.1)]))
  constructor
  · simp only [grad,eq]
  · unfold value
    exact le_antisymm h' (by linarith [mul_nonneg hp.le (sq_nonneg ‖(M.pt x).1-u.1‖)])

theorem nonneg (hn : ∀ u ∈ M.S, 0 ≤ energy M.m u) (x : E) : 0 ≤ M.value x := by
  unfold value cost
  exact add_nonneg (hn _ (M.mem x)) (by positivity)

theorem pl {a : ℝ} (ha : 0 < a)
    (hs : ∀ u ∈ M.S, ∀ g : E, Support M.S M.m u g → 2*a*energy M.m u ≤ ‖g‖^2)
    (x : E) : 2*(a/(1+a))*M.value x ≤ ‖M.grad x‖^2 := by
  have h := hs _ (M.mem x) _ (M.support x)
  have eq : M.value x = energy M.m (M.pt x) + ‖M.grad x‖^2 / 2 := rfl
  rw [eq]
  field_simp
  linarith

theorem convex_of_nonpos (hm : M.m ≤ 0) : ConvexOn ℝ univ M.value := by
  have hlin : ∀ x y, M.value x + ⟪M.grad x,y-x⟫ ≤ M.value y := by
    intro x y
    have h := (M.support x).weak (M.mem y)
    have h1 := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hm
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖(M.pt y).1-(M.pt x).1‖)
    change energy M.m (M.pt x) + ‖M.grad x‖^2 / 2 + _ ≤
      energy M.m (M.pt y) + ‖M.grad y‖^2 / 2
    have he : y-x = M.grad y-M.grad x + ((M.pt y).1-(M.pt x).1) := by
      unfold grad
      abel
    rw [he, inner_add_right, inner_sub_right (𝕜 := ℝ) (M.grad x) (M.grad y),
      real_inner_self_eq_norm_sq]
    have hsq := sq_nonneg ‖M.grad x-M.grad y‖
    rw [norm_sub_sq_real] at hsq
    linarith only [h1,h,hsq]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let u := a • x + b • y
  have h1 := mul_le_mul_of_nonneg_left (hlin u x) ha
  have h2 := mul_le_mul_of_nonneg_left (hlin u y) hb
  have h3 : a * ⟪M.grad u,x-u⟫ + b * ⟪M.grad u,y-u⟫ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simp [u]
  change M.value u ≤ a*M.value x+b*M.value y
  linarith only [h1,h2,h3,congrArg (fun t : ℝ => t*M.value u) hab]

end Lift
end PL01
