import Family.Earliest
/-! Interpolation by midpoint closure and a countable set of quadratic tests. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

/-- A first order sample, with target zero already subtracted. -/
structure Site (E : Type*) where
  x : E
  val : ℝ
  g : E

def Site.y (s : Site E) := s.x - s.g
def Site.rest (s : Site E) := s.val - ‖s.g‖^2/2
def Site.lift (s : Site E) (m : ℝ) : E × ℝ :=
  (s.y, s.rest+m/2*‖s.y‖^2)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma Site.energy_lift (s : Site E) (m : ℝ) :
    energy m (s.lift m) = s.rest := by
  simp [lift,energy]

/-- The PL target and the smooth function, with no minimizer given. -/
def Realizes (F : Smooth E) (p ℓ : ℝ) (S : Set (Site E)) :=
  Strong F ℓ ∧ PL F p ∧ IsGLB (range F.f) 0 ∧
    ∀ s ∈ S, F.f s.x=s.val ∧ F.g s.x=s.g

def time (n : ℕ) : ℝ := 1/((n:ℝ)+2)

def denominator (a m t : ℝ) := 1+2*a*t-a*m*t^2
def factor (a m t : ℝ) := (1+a*t)/denominator a m t

/-- The sign convention for m is minus the lower curvature before
taking the unit-parameter envelope. The heights in the pairs are shifted. -/
def Next (a m t : ℝ) (u v : E × ℝ) : Prop :=
  energy m v + ‖v.1-u.1‖^2/(2*t) ≤ factor a m t * energy m u

def half {V : Type*} [AddCommGroup V] [Module ℝ V] (u v : V) :=
  (1/2:ℝ) • u + (1/2:ℝ) • v

/-- All tests are linear in the Gram entries and the shifted heights. -/
structure Rules (a m : ℝ) (S : Set (Site E)) (K : Set (E × ℝ)) : Prop where
  first : ∀ s ∈ S, s.lift m ∈ K
  nn : ∀ u ∈ K, 0 ≤ energy m u
  contact : ∀ s ∈ S, Support K m (s.lift m) s.g
  midpoint : ∀ u ∈ K, ∀ v ∈ K, half u v ∈ K
  step : ∀ u ∈ K, ∀ n : ℕ, ∃ v ∈ K, Next a m (time n) u v

lemma time_pos (n : ℕ) : 0 < time n := by unfold time; positivity
lemma time_lt (n : ℕ) : time n < 1 := by
  rw [time,div_lt_iff₀ (by positivity)]
  linarith [(show (0:ℝ) ≤ (n:ℝ) by positivity)]

lemma time_lim : Tendsto time atTop (𝓝 0) := by
  unfold time
  simpa using (tendsto_add_atTop_iff_nat 2).2
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))

variable {a m t : ℝ}

lemma den_pos (ha : 0 < a) (hm : m ≤ 1/2) (ht : 0 < t) (ht' : t < 1) :
    0 < denominator a m t := by
  have h : 0 < 2-m*t := by nlinarith
  unfold denominator
  linarith only [mul_pos (mul_pos ha ht) h]

omit [CompleteSpace E] in
lemma energy_half (m : ℝ) (u v : E × ℝ) :
    energy m (half u v) = (energy m u + energy m v)/2 + m/8*‖v.1-u.1‖^2 := by
  have he : (half u v).1 = (1/2:ℝ) • (u.1+v.1) := by
    simp [half,smul_add]
  rw [energy,he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    mul_pow (1/2:ℝ),norm_add_sq_real,norm_sub_sq_real,real_inner_comm v.1 u.1]
  simp only [energy,half,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  ring

omit [CompleteSpace E] in
lemma cost_half (m : ℝ) (x : E) (u v : E × ℝ) :
    cost m x (half u v) = (cost m x u + cost m x v)/2 - (1-m)/8*‖v.1-u.1‖^2 := by
  have he : x-(half u v).1 = (1/2:ℝ) • ((x-u.1)+(x-v.1)) := by
    simp only [half,Prod.fst_add,Prod.smul_fst]
    module
  simp only [cost,energy_half]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),
    mul_pow (1/2:ℝ),norm_add_sq_real,show v.1-u.1=x-u.1-(x-v.1) by abel,norm_sub_sq_real (x-u.1)]
  ring

omit [CompleteSpace E] in
lemma support_iff {K : Set (E × ℝ)} {u : E × ℝ} {g : E} :
    Support K m u g ↔ ∀ v ∈ K,
      energy m u + ⟪g,v.1-u.1⟫ - m/2*‖v.1-u.1‖^2 ≤ energy m v := by
  refine ⟨fun h _ hv => h.weak hv, ?_⟩
  intro h v hv
  have hh := h v hv
  rw [inner_add_left,real_inner_smul_left,inner_sub_right (𝕜:=ℝ) u.1,
    real_inner_self_eq_norm_sq,real_inner_comm v.1 u.1]
  unfold energy at hh
  rw [norm_sub_sq_real] at hh
  linarith only [hh]

omit [CompleteSpace E] in
lemma combine_square (x y z : E) (ht : 0 < t) (ht' : t < 1) :
    ‖x-z‖^2/2 ≤ ‖z-y‖^2/(2*t)+‖x-y‖^2/(2*(1-t)) := by
  have hh := sq_nonneg ‖t • (x-y)+(1-t) • (z-y)‖
  have ht1 := sub_pos.mpr ht'
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos ht1] at hh
  rw [show x-z=x-y-(z-y) by abel,norm_sub_sq_real (x-y)]
  field_simp
  linarith only [hh]
